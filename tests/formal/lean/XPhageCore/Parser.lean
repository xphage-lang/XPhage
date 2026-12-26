/- XPhage formal core — Parser: lexer, Pratt parser, statement parser, ownership sema.
   Split from the single-file XPhageCore.lean;
   declaration names and statements unchanged. -/

import XPhageCore.Frontend

namespace XPhageCore

/- ── Front-end core: real lexer tokenisation and Pratt
   grammar fragment ──

   Research grounding (ideas in XPhage's own form, no code
   copied): Lasser & Egolf, "Verbatim: A Verified Lexer
   Generator", LangSec 2021 — a lexer is correct against the
   maximal-munch specification when each token is the longest
   pfx matching a lexical rule, and that specification
   determines tokenisation uniquely.  Chassot & Kunčak,
   "Formally Verified Linear-Time Invertible Lexing",
   arXiv:2510.18479 — longest-match lexing plus invertibility:
   printing a token sequence and re-lexing returns it, under
   a separability condition on adjacent tokens (here: one
   space separator and canonical spellings).  Pratt, "Top
   Down Operator Precedence", POPL 1973 — precedence as data
   with a minimum-binding-power threshold, which is the shape
   of the real parser's `parse_expr(Prec)` loop
   (compiler/xphage_parse/src/parser.cpp) and its
   `token_prec` / `is_right_assoc` tables, mirrored below.

   Coverage, honestly: the token rules below mirror
   compiler/xphage_lexer/src/lexer.cpp — the exact 83-word
   keyword table, word/identifier maximal munch, decimal /
   hex / binary integers with `_` separators normalised the
   same way, float fraction and exponent forms, the type
   suffix table with its boundary rule and the legacy `f`
   suffix, the after-`.` tuple-index number rule, strings
   and f-strings with the simple escapes plus `\xNN` and
   `\u{...}`, char literals, `~link` versus `~`, every
   multi-character operator by longest match, whitespace and
   line/block comments, an error token for an unexpected
   character, and the EOF sentinel.  The grammar fragment
   mirrors the Pratt precedence table and right-associativity
   of the assignment operators exactly, pfx unary
   `-`/`!`/`~`, parentheses, and a statement/declaration
   fragment (`pulse` with mode-qualified parameters and
   return, `shadow`, `return`, `beam`, `if`/`else`, `while`,
   expression statements, optional semicolons).
   Not modelled: line/column positions and the lexer's error
   list (an unterminated string/comment still tokenises the
   same way, but no diagnostic is recorded), UTF-8 decoding
   inside char literals beyond the code point of a single
   `Char`, f-string interpolation parsing (the raw f-string
   token is modelled; `attach_fstring_parts` is not),
   postfix call/index/member/`?` parsing, generics, and the
   rest of the declaration grammar.  Nothing here shows the
   C++ lexer or parser emits this shape; this is a mechanised
   model of the stated fragment, not a whole-language claim,
   and the limitations section stays. -/

/-- One front-end token.  Operator and punctuation tokens keep
    their spelling, as the real `Token.value` does; literal
    tokens keep their (normalised) text and type suffix. -/
inductive FrontTok where
  | ident (s : String)
  | keyword (s : String)
  | intLit (s : String) (suffix : String)
  | floatLit (s : String) (suffix : String)
  | stringLit (s : String)
  | fstringLit (s : String)
  | charLit (n : Nat)
  | op (s : String)
  | link
  | error (c : Char)
  | eof
  deriving DecidableEq, Repr

def isDigitC (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57
def isAlphaC (c : Char) : Bool :=
  (65 ≤ c.toNat && c.toNat ≤ 90) || (97 ≤ c.toNat && c.toNat ≤ 122)
def isWordC (c : Char) : Bool := isAlphaC c || isDigitC c || c == '_'
def isWsC (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  c.toNat == 11 || c.toNat == 12
def isHexC (c : Char) : Bool :=
  isDigitC c || (65 ≤ c.toNat && c.toNat ≤ 70) ||
  (97 ≤ c.toNat && c.toNat ≤ 102)

theorem dropWhile_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : p a
      · simp [List.dropWhile_cons_of_pos h]; omega
      · simp [List.dropWhile_cons_of_neg h]

theorem takeWhile_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : p a
      · simp [List.takeWhile_cons_of_pos h]; omega
      · simp [List.takeWhile_cons_of_neg h]

/-- The exact keyword table of the real lexer
    (`KEYWORDS` in lexer.cpp), in source order. -/
def frontKeywords : List String :=
  ["pulse", "atom", "shadow", "global", "return", "if",
    "elif", "else", "while", "for", "in", "break",
    "continue", "beam", "scan", "bypass", "quantum", "chronos",
    "ether", "matrix", "synapse", "void", "vortex", "realm",
    "forge", "nexus", "flux", "probe", "diverge", "emit",
    "absorb", "weave", "strand", "mesh", "cast", "spawn",
    "impl", "self", "own", "ref", "mut_ref", "async",
    "await", "yield", "use", "pub", "priv", "const",
    "static", "unsafe", "extern", "as", "typeof", "sizeof",
    "lambda", "proc", "glob", "env", "enum", "capsule",
    "int", "float", "bool", "str", "auto", "true",
    "false", "null", "fusion", "Orbit", "OrbitH", "Canvas",
    "Scaffold", "Layer", "Vision", "Signal", "Trigger", "Input",
    "Toggle", "Slider", "Image", "Spacer", "Divider"]

/-- Drop through the closing `*/` of a block comment (the
    opening `/*` is already consumed).  An unterminated block
    comment consumes to end of input, as the real lexer does
    (it also records an error; diagnostics are not modelled). -/
def dropBlockComment : List Char → List Char
  | '*' :: '/' :: rest => rest
  | _ :: rest => dropBlockComment rest
  | [] => []

theorem dropBlockComment_length_le (s : List Char) :
    (dropBlockComment s).length ≤ s.length := by
  fun_induction dropBlockComment s with
  | case1 rest => simp; omega
  | case2 a rest ih => simp at ih ⊢; omega
  | case3 => simp

/-- Skip whitespace and comments, mirroring
    `skip_ws_and_comments`: `isspace` characters, `//` to end
    of line, and non-nested `/* ... */`.  Fuel-bounded; the
    wrapper supplies more fuel than the input length. -/
def skipTriviaFuel : Nat → List Char → List Char
  | 0, s => s
  | _fuel + 1, [] => []
  | fuel + 1, c :: rest =>
      if isWsC c then skipTriviaFuel fuel rest
      else if c == '/' then
        match rest with
        | '/' :: rest' =>
            skipTriviaFuel fuel (rest'.dropWhile (· != '\n'))
        | '*' :: rest' =>
            skipTriviaFuel fuel (dropBlockComment rest')
        | _ => c :: rest
      else c :: rest

def skipTrivia (s : List Char) : List Char :=
  skipTriviaFuel (s.length + 1) s

/-- Value of a hex digit character (0 for non-hex). -/
def hexVal (c : Char) : Nat :=
  if isDigitC c then c.toNat - 48
  else if 97 ≤ c.toNat && c.toNat ≤ 102 then c.toNat - 87
  else if 65 ≤ c.toNat && c.toNat ≤ 70 then c.toNat - 55
  else 0

/-- Consume hex digits, accumulating value and count. -/
def scanHexDigits : List Char → Nat → Nat → Nat × Nat × List Char
  | [], v, n => (v, n, [])
  | c :: rest, v, n =>
      if isHexC c then scanHexDigits rest (v * 16 + hexVal c) (n + 1)
      else (v, n, c :: rest)

theorem scanHexDigits_rest_length_le (l : List Char) (v n : Nat) :
    (scanHexDigits l v n).2.2.length ≤ l.length := by
  induction l generalizing v n with
  | nil => simp [scanHexDigits]
  | cons c l ih =>
      by_cases h : isHexC c
      · simp [scanHexDigits, h]
        have := ih (v := v * 16 + hexVal c) (n := n + 1)
        omega
      · simp [scanHexDigits, h]

/-- The `\u{H...}` escape body after `\u`: a Unicode scalar
    value in braces, at most 8 hex digits. -/
def scanUnicodeEscape : List Char → Option (Nat × List Char)
  | '{' :: rest =>
      match scanHexDigits rest 0 0 with
      | (v, n, '}' :: rest') =>
          if 0 < n && n ≤ 8 && v ≤ 1114111 &&
              !(55296 ≤ v && v ≤ 57343)
          then some (v, rest') else none
      | _ => none
  | _ => none

theorem scanUnicodeEscape_rest_length_lt {s rest : List Char}
    {cp : Nat} (h : scanUnicodeEscape s = some (cp, rest)) :
    rest.length < s.length := by
  cases s with
  | nil => simp [scanUnicodeEscape] at h
  | cons c s =>
      by_cases hc : c = '{'
      · subst hc
        simp only [scanUnicodeEscape] at h
        split at h
        · rename_i v n rest' heq
          have hle := scanHexDigits_rest_length_le s 0 0
          rw [heq] at hle
          simp at hle
          split at h <;> simp_all <;> omega
        · simp at h
      · have : scanUnicodeEscape (c :: s) = none := by
          unfold scanUnicodeEscape
          split
          · rename_i h1; exact absurd (List.head_eq_of_cons_eq h1) hc
          · rfl
        rw [this] at h; cases h

/-- One escape sequence after a backslash, mirroring
    `lex_escape`: the simple escapes, `\xNN` (at most 0x7F),
    and `\u{H...}`.  `none` is the unknown escape. -/
def scanEscape : List Char → Option (Nat × List Char)
  | 'n' :: rest => some (10, rest)
  | 'r' :: rest => some (13, rest)
  | 't' :: rest => some (9, rest)
  | '0' :: rest => some (0, rest)
  | '\\' :: rest => some (92, rest)
  | '\'' :: rest => some (39, rest)
  | '"' :: rest => some (34, rest)
  | '{' :: rest => some (123, rest)
  | 'x' :: a :: b :: rest =>
      if isHexC a && isHexC b && hexVal a * 16 + hexVal b ≤ 127
      then some (hexVal a * 16 + hexVal b, rest) else none
  | 'u' :: rest => scanUnicodeEscape rest
  | _ => none

theorem scanEscape_rest_length_lt {s rest : List Char} {cp : Nat}
    (h : scanEscape s = some (cp, rest)) : rest.length < s.length := by
  cases s with
  | nil => simp [scanEscape] at h
  | cons a s =>
      by_cases ha : a = 'u'
      · subst ha
        have h' : scanEscape ('u' :: s) = scanUnicodeEscape s := rfl
        rw [h'] at h
        have := scanUnicodeEscape_rest_length_lt h
        simp; omega
      · unfold scanEscape at h
        split at h <;> simp_all <;> omega

/-- Scan a string body (opening quote consumed) to the closing
    quote, decoding escapes; an unknown escape is kept as
    written, exactly as the real lexer keeps it.  An
    unterminated string consumes to end of input.
    Fuel-bounded; the wrapper supplies more fuel than the
    input length. -/
def scanStringFuel : Nat → List Char → String × List Char
  | 0, s => ("", s)
  | _fuel + 1, [] => ("", [])
  | fuel + 1, c :: rest =>
      if c = '"' then ("", rest)
      else if c = '\\' then
        match scanEscape rest with
        | some (cp, rest') =>
            let (s, rest'') := scanStringFuel fuel rest'
            (String.singleton (Char.ofNat cp) ++ s, rest'')
        | none =>
            match rest with
            | c' :: rest' =>
                let (s, rest'') := scanStringFuel fuel rest'
                ("\\" ++ String.singleton c' ++ s, rest'')
            | [] => ("\\", [])
      else
        let (s, rest') := scanStringFuel fuel rest
        (String.singleton c ++ s, rest')

def scanStringBody (s : List Char) : String × List Char :=
  scanStringFuel (s.length + 1) s

theorem scanStringFuel_rest_length_le :
    ∀ (fuel : Nat) (s : List Char),
      (scanStringFuel fuel s).2.length ≤ s.length := by
  intro fuel
  induction fuel with
  | zero => intro s; simp [scanStringFuel]
  | succ fuel ih =>
      intro s
      cases s with
      | nil => simp [scanStringFuel]
      | cons c s =>
          by_cases hc : c = '"'
          · subst hc; simp [scanStringFuel]
          · by_cases hb : c = '\\'
            · subst hb
              simp only [scanStringFuel]
              split
              · rename_i h; exact absurd h (by decide)
              · split
                · split
                  · rename_i cp rest' heq
                    have hle := scanEscape_rest_length_lt heq
                    have := ih rest'
                    dsimp only
                    simp only [List.length_cons]
                    omega
                  · split
                    · rename_i c' rest' heq
                      have := ih rest'
                      simp at this ⊢; omega
                    · simp
                · rename_i h; exact absurd trivial h
            · simp only [scanStringFuel]
              split
              · rename_i h; exact absurd h hc
              · have := ih s
                dsimp only
                simp at this ⊢; omega

theorem scanStringBody_rest_length_le (s : List Char) :
    (scanStringBody s).2.length ≤ s.length :=
  scanStringFuel_rest_length_le _ s

/-- Decimal digit run with `_` separators between digits,
    mirroring the real number loop: an underscore is consumed
    only when a digit follows it and a digit precedes it
    (the caller starts the run at a digit).  Underscores are
    dropped from the returned text. -/
def digitRun : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
      if isDigitC c then
        let (ds, rest') := digitRun rest
        (c :: ds, rest')
      else if c = '_' then
        match rest with
        | d :: _ =>
            if isDigitC d then digitRun rest
            else ([], c :: rest)
        | [] => ([], [c])
      else ([], c :: rest)

theorem digitRun_rest_length_le (s : List Char) :
    (digitRun s).2.length ≤ s.length := by
  induction s with
  | nil => simp [digitRun]
  | cons c s ih =>
      by_cases hc : isDigitC c
      · have : digitRun (c :: s) =
            (c :: (digitRun s).1, (digitRun s).2) := by
          simp [digitRun, hc]
        rw [this]
        dsimp only
        simp at ih ⊢; omega
      · by_cases hu : c = '_'
        · subst hu
          cases s with
          | nil => simp [digitRun, show isDigitC '_' = false from rfl]
          | cons d s =>
              by_cases hd : isDigitC d
              · have h1 : digitRun ('_' :: d :: s) =
                    digitRun (d :: s) := by
                  simp [digitRun, hd, show isDigitC '_' = false from rfl]
                rw [h1]
                have h2 := ih
                simp at h2 ⊢; omega
              · simp [digitRun, hd, show isDigitC '_' = false from rfl]
        · simp [digitRun, hc, hu]

theorem digitRun_rest_length_lt {c : Char} {s : List Char}
    (hc : isDigitC c) :
    (digitRun (c :: s)).2.length < (c :: s).length := by
  have h := digitRun_rest_length_le s
  have heq : digitRun (c :: s) =
      (c :: (digitRun s).1, (digitRun s).2) := by
    simp [digitRun, hc]
  rw [heq]
  dsimp only
  simp at h ⊢; omega

/-- Type suffix table of the real lexer, longest first. -/
def frontSuffixes : List String :=
  ["isize", "usize", "i16", "i32", "i64", "u16", "u32", "u64",
   "f32", "f64", "i8", "u8"]

/-- A suffix matches only at a word boundary: the character
    after it must not be alphanumeric or `_`. -/
def matchSuffixAt (sfx : String) (s : List Char) :
    Option (List Char) :=
  if sfx.toList.isPrefixOf s then
    let rest := s.drop sfx.length
    match rest with
    | c :: _ => if isWordC c then none else some rest
    | [] => some rest
  else none

def lexSuffixGo (s : List Char) : List String → String × List Char
  | [] => ("", s)
  | x :: xs =>
      match matchSuffixAt x s with
      | some rest => (x, rest)
      | none => lexSuffixGo s xs

def lexSuffix (s : List Char) : String × List Char :=
  lexSuffixGo s frontSuffixes

theorem lexSuffixGo_rest_length_le (s : List Char) :
    ∀ (xs : List String), (lexSuffixGo s xs).2.length ≤ s.length := by
  intro xs
  induction xs with
  | nil => simp [lexSuffixGo]
  | cons x xs ih =>
      simp only [lexSuffixGo]
      split
      · rename_i rest heq
        unfold matchSuffixAt at heq
        dsimp only at heq
        split at heq
        · split at heq
          · split at heq
            · cases heq
            · cases heq; simp
          · cases heq; simp
        · cases heq
      · exact ih

theorem lexSuffix_rest_length_le (s : List Char) :
    (lexSuffix s).2.length ≤ s.length :=
  lexSuffixGo_rest_length_le s frontSuffixes

/-- Optional fraction `.digits`: the dot is consumed only
    when a digit follows it, so `1..10` is `1`, `..`, `10`
    and `t.0.0` never merges into a float. -/
def lexFraction (s : List Char) : String × Bool × List Char :=
  match s with
  | '.' :: d :: rest =>
      if isDigitC d then
        let (ds, rest') := digitRun (d :: rest)
        ("." ++ String.ofList ds, true, rest')
      else ("", false, s)
  | _ => ("", false, s)

theorem lexFraction_rest_length_le (s : List Char) :
    (lexFraction s).2.2.length ≤ s.length := by
  cases s with
  | nil => simp [lexFraction]
  | cons c s =>
      by_cases hc : c = '.'
      · subst hc
        cases s with
        | nil => simp [lexFraction]
        | cons d s =>
            by_cases hd : isDigitC d
            · have h := digitRun_rest_length_le (d :: s)
              simp [lexFraction, hd] at h ⊢; omega
            · simp [lexFraction, hd]
      · cases s with
        | nil => simp [lexFraction, hc]
        | cons d s => simp [lexFraction, hc]

/-- Optional exponent: `e`/`E`, optional sign, and digits are
    consumed only when digits actually follow, so `5 e` stays
    two tokens. -/
def lexExponent (s : List Char) : String × Bool × List Char :=
  match s with
  | e :: rest =>
      if e = 'e' || e = 'E' then
        match rest with
        | sign :: d :: rest' =>
            if (sign = '+' || sign = '-') && isDigitC d then
              let ds := (d :: rest').takeWhile isDigitC
              (String.singleton e ++ String.singleton sign ++
                String.ofList ds, true,
               (d :: rest').dropWhile isDigitC)
            else if isDigitC sign then
              let ds := rest.takeWhile isDigitC
              (String.singleton e ++ String.ofList ds, true,
               rest.dropWhile isDigitC)
            else ("", false, s)
        | [d] =>
            if isDigitC d then
              (String.singleton e ++ String.singleton d, true, [])
            else ("", false, s)
        | [] => ("", false, s)
      else ("", false, s)
  | [] => ("", false, s)

theorem lexExponent_rest_length_le (s : List Char) :
    (lexExponent s).2.2.length ≤ s.length := by
  cases s with
  | nil => simp [lexExponent]
  | cons e rest =>
      by_cases he : e = 'e' ∨ e = 'E'
      · cases rest with
        | nil => simp [lexExponent, he]
        | cons sign rest =>
            cases rest with
            | nil =>
                by_cases hd : isDigitC sign
                · simp [lexExponent, he, hd]
                · simp [lexExponent, he, hd]
            | cons d rest =>
                by_cases hcond :
                    ((sign = '+' ∨ sign = '-') ∧ isDigitC d)
                · have h := dropWhile_length_le isDigitC (d :: rest)
                  simp [lexExponent, he, hcond] at h ⊢; omega
                · by_cases hd : isDigitC sign
                  · have h := dropWhile_length_le isDigitC
                      (sign :: d :: rest)
                    simp [lexExponent, he, hcond, hd] at h ⊢; omega
                  · simp [lexExponent, he, hcond, hd]
      · cases rest with
        | nil => simp [lexExponent, he]
        | cons sign rest =>
            cases rest with
            | nil => simp [lexExponent, he]
            | cons d rest => simp [lexExponent, he]

/-- Type suffix or the legacy bare `f` float suffix.  Returns
    the suffix text, extra literal text (the legacy `f`), and
    whether the suffix makes the literal a float. -/
def lexSuffixOrLegacy (s : List Char) :
    String × String × Bool × List Char :=
  match lexSuffix s with
  | (sfx, rest) =>
      if sfx ≠ "" then
        (sfx, "", sfx.toList.head? = some 'f', rest)
      else
        match s with
        | c :: rest' =>
            if c = 'f' || c = 'F' then ("", "f", true, rest')
            else ("", "", false, s)
        | [] => ("", "", false, s)

theorem lexSuffixOrLegacy_rest_length_le (s : List Char) :
    (lexSuffixOrLegacy s).2.2.2.length ≤ s.length := by
  unfold lexSuffixOrLegacy
  split
  · rename_i sfx rest heq
    have h := lexSuffix_rest_length_le s
    rw [heq] at h
    dsimp only at h
    split
    · dsimp only; omega
    · split
      · split <;> dsimp only <;> simp
      · dsimp only; simp

/-- Decimal number: digit run, fraction, exponent, suffix. -/
def lexDecimal (s : List Char) : FrontTok × List Char :=
  let (ds, r1) := digitRun s
  let (frac, isF1, r2) := lexFraction r1
  let (exp, isF2, r3) := lexExponent r2
  let (sfx, extra, isF3, r4) := lexSuffixOrLegacy r3
  let text := String.ofList ds ++ frac ++ exp ++ extra
  (if isF1 || isF2 || isF3 then FrontTok.floatLit text sfx
   else FrontTok.intLit text sfx, r4)

theorem lexDecimal_rest_length_lt {c : Char} {s : List Char}
    (hc : isDigitC c) :
    (lexDecimal (c :: s)).2.length < (c :: s).length := by
  have h1 := digitRun_rest_length_lt (s := s) hc
  have h2 := lexFraction_rest_length_le (digitRun (c :: s)).2
  have h3 := lexExponent_rest_length_le
    (lexFraction (digitRun (c :: s)).2).2.2
  have h4 := lexSuffixOrLegacy_rest_length_le
    (lexExponent (lexFraction (digitRun (c :: s)).2).2.2).2.2
  have heq : (lexDecimal (c :: s)).2 =
      (lexSuffixOrLegacy
        (lexExponent (lexFraction (digitRun (c :: s)).2).2.2).2.2).2.2.2 :=
    rfl
  rw [heq]
  omega

/-- Hex/binary number, normalised to decimal text as the real
    lexer normalises it; a literal needing more than 64 bits
    is left as written.  `0x`/`0b` with no digits falls back
    to the plain number `0`. -/
def lexRadix (base : Nat) (p : Char → Bool) (pfx : String)
    (s : List Char) : FrontTok × List Char :=
  match s with
  | '0' :: _ :: rest =>
      let run := rest.takeWhile (fun c => p c || c == '_')
      let digits := run.filter (· != '_')
      if digits.isEmpty then lexDecimal s
      else
        let v := digits.foldl
          (fun acc c => acc * base + hexVal c) 0
        let after := rest.dropWhile (fun c => p c || c == '_')
        let (sfx, rest') := lexSuffix after
        let text :=
          if v ≤ 18446744073709551615 then toString v
          else pfx ++ String.ofList run
        (FrontTok.intLit text sfx, rest')
  | _ => lexDecimal s

theorem lexRadix_rest_length_lt {base : Nat} {p : Char → Bool}
    {pfx : String} {s : List Char}
    (hc : isDigitC '0') :
    (lexRadix base p pfx ('0' :: s)).2.length <
      ('0' :: s).length := by
  unfold lexRadix
  dsimp only
  split
  · split
    · exact lexDecimal_rest_length_lt hc
    · rename_i rest heq hne
      have h1 := dropWhile_length_le (fun c => p c || c == '_') rest
      have h2 := lexSuffix_rest_length_le
        (rest.dropWhile (fun c => p c || c == '_'))
      dsimp only
      have hs : rest.length < s.length := by simp_all
      simp at h1 ⊢; omega
  · exact lexDecimal_rest_length_lt hc

/-- Number token.  After a `.` the number is a tuple
    positional index: digits only, never a float. -/
def lexNumber (afterDot : Bool) (s : List Char) :
    FrontTok × List Char :=
  if afterDot then
    let (ds, rest) := digitRun s
    (FrontTok.intLit (String.ofList ds) "", rest)
  else
    match s with
    | '0' :: x :: _ =>
        if x = 'x' || x = 'X' then
          lexRadix 16 isHexC "0x" s
        else if x = 'b' || x = 'B' then
          lexRadix 2 (fun c => c == '0' || c == '1') "0b" s
        else lexDecimal s
    | _ => lexDecimal s

theorem lexNumber_rest_length_lt {afterDot : Bool}
    {c : Char} {s : List Char} (hc : isDigitC c) :
    (lexNumber afterDot (c :: s)).2.length < (c :: s).length := by
  unfold lexNumber
  split
  · dsimp only
    exact digitRun_rest_length_lt hc
  · split
    · split
      · rename_i x rest heq hx
        have hc0 : c = '0' := by
          have := List.head_eq_of_cons_eq heq; exact this
        subst hc0
        exact lexRadix_rest_length_lt (by decide)
      · split
        · rename_i x rest heq hx hx2
          have hc0 : c = '0' := List.head_eq_of_cons_eq heq
          subst hc0
          exact lexRadix_rest_length_lt (by decide)
        · exact lexDecimal_rest_length_lt hc
    · exact lexDecimal_rest_length_lt hc

/-- Char literal body (opening quote consumed): one character
    or one escape, then the closing quote.  The value is the
    Unicode code point.  Malformed-literal diagnostic
    recovery is not modelled. -/
def lexCharBody (s : List Char) : FrontTok × List Char :=
  match s with
  | '\\' :: rest =>
      match scanEscape rest with
      | some (cp, rest') =>
          match rest' with
          | '\'' :: rest'' => (FrontTok.charLit cp, rest'')
          | _ => (FrontTok.charLit cp, rest')
      | none => (FrontTok.charLit 65533, rest)
  | c :: '\'' :: rest =>
      if c ≠ '\'' && c ≠ '\n' then
        (FrontTok.charLit c.toNat, rest)
      else (FrontTok.charLit 0, s)
  | _ => (FrontTok.charLit 0, s)

theorem lexCharBody_rest_length_le (s : List Char) :
    (lexCharBody s).2.length ≤ s.length := by
  unfold lexCharBody
  split
  · split
    · rename_i rest cp rest' heq hesc
      have h := scanEscape_rest_length_lt hesc
      split <;> dsimp only <;> simp at h ⊢ <;> omega
    · dsimp only; simp
  · split <;> dsimp only <;> simp <;> omega
  · dsimp only; simp

/-- Operator/punctuation token by longest match, mirroring
    the real lexer's switch: three-character `<<=`/`>>=`,
    every two-character operator, then single characters;
    anything else is the error token. -/
def lexOpOrError : List Char → FrontTok × List Char
  | '<' :: '<' :: '=' :: rest => (FrontTok.op "<<=", rest)
  | '>' :: '>' :: '=' :: rest => (FrontTok.op ">>=", rest)
  | '+' :: '=' :: rest => (FrontTok.op "+=", rest)
  | '-' :: '>' :: rest => (FrontTok.op "->", rest)
  | '-' :: '=' :: rest => (FrontTok.op "-=", rest)
  | '*' :: '=' :: rest => (FrontTok.op "*=", rest)
  | '/' :: '=' :: rest => (FrontTok.op "/=", rest)
  | '%' :: '=' :: rest => (FrontTok.op "%=", rest)
  | '=' :: '=' :: rest => (FrontTok.op "==", rest)
  | '=' :: '>' :: rest => (FrontTok.op "=>", rest)
  | '!' :: '=' :: rest => (FrontTok.op "!=", rest)
  | '<' :: '=' :: rest => (FrontTok.op "<=", rest)
  | '<' :: '<' :: rest => (FrontTok.op "<<", rest)
  | '>' :: '=' :: rest => (FrontTok.op ">=", rest)
  | '>' :: '>' :: rest => (FrontTok.op ">>", rest)
  | '&' :: '&' :: rest => (FrontTok.op "&&", rest)
  | '&' :: '=' :: rest => (FrontTok.op "&=", rest)
  | '^' :: '=' :: rest => (FrontTok.op "^=", rest)
  | '|' :: '>' :: rest => (FrontTok.op "|>", rest)
  | '|' :: '|' :: rest => (FrontTok.op "||", rest)
  | '|' :: '=' :: rest => (FrontTok.op "|=", rest)
  | '.' :: '.' :: rest => (FrontTok.op "..", rest)
  | ':' :: ':' :: rest => (FrontTok.op "::", rest)
  | c :: rest =>
      if c ∈ ['+', '-', '*', '/', '%', '=', '!', '<', '>', '&',
               '^', '.', ':', '|', '?', '(', ')', '{', '}', '[',
               ']', ',', ';', '@', '~'] then
        (FrontTok.op (String.singleton c), rest)
      else (FrontTok.error c, rest)
  | [] => (FrontTok.eof, [])

theorem lexOpOrError_rest_length_lt {c : Char} {s : List Char} :
    (lexOpOrError (c :: s)).2.length < (c :: s).length := by
  unfold lexOpOrError
  split <;> simp_all <;>
    first | omega | (split <;> simp_all <;> omega)

/-- One token from the head of the input, in the real lexer's
    dispatch order: f-string, number, word (keyword table or
    identifier), string, char, `~link`/`~`, operator. -/
def lexOne (afterDot : Bool) : List Char → FrontTok × List Char
  | [] => (FrontTok.eof, [])
  | c :: rest =>
      if c = 'f' && rest.head? = some '"' then
        let (s, rest') := scanStringBody rest.tail
        (FrontTok.fstringLit s, rest')
      else if isDigitC c then
        lexNumber afterDot (c :: rest)
      else if isAlphaC c || c = '_' then
        let w := (c :: rest).takeWhile isWordC
        let r := (c :: rest).dropWhile isWordC
        (if frontKeywords.contains (String.ofList w) then
           FrontTok.keyword (String.ofList w)
         else FrontTok.ident (String.ofList w), r)
      else if c = '"' then
        let (s, rest') := scanStringBody rest
        (FrontTok.stringLit s, rest')
      else if c = '\'' then
        lexCharBody rest
      else if c = '~' then
        let w := rest.takeWhile isWordC
        if String.ofList w = "link" then
          (FrontTok.link, rest.dropWhile isWordC)
        else (FrontTok.op "~", rest)
      else lexOpOrError (c :: rest)

theorem lexDecimal_ne_eof (s : List Char) :
    (lexDecimal s).1 ≠ FrontTok.eof := by
  unfold lexDecimal
  dsimp only
  split <;> simp

theorem lexRadix_ne_eof {base : Nat} {p : Char → Bool}
    {pfx : String} {s : List Char} :
    (lexRadix base p pfx s).1 ≠ FrontTok.eof := by
  unfold lexRadix
  dsimp only
  split
  · split
    · exact lexDecimal_ne_eof _
    · dsimp only; simp
  · exact lexDecimal_ne_eof _

theorem lexNumber_ne_eof {afterDot : Bool} {s : List Char} :
    (lexNumber afterDot s).1 ≠ FrontTok.eof := by
  unfold lexNumber
  split
  · dsimp only; simp
  · split
    · split
      · exact lexRadix_ne_eof
      · split
        · exact lexRadix_ne_eof
        · exact lexDecimal_ne_eof _
    · exact lexDecimal_ne_eof _

theorem lexCharBody_ne_eof (s : List Char) :
    (lexCharBody s).1 ≠ FrontTok.eof := by
  unfold lexCharBody
  split
  · split
    · split <;> simp
    · simp
  · split <;> simp
  · simp

theorem lexOpOrError_ne_eof {c : Char} {s : List Char} :
    (lexOpOrError (c :: s)).1 ≠ FrontTok.eof := by
  unfold lexOpOrError
  split <;> simp_all <;>
    first | simp | (split <;> simp_all)

theorem lexOne_ne_eof {afterDot : Bool} {c : Char}
    {s : List Char} : (lexOne afterDot (c :: s)).1 ≠ FrontTok.eof := by
  simp only [lexOne]
  split
  · dsimp only; simp
  · split
    · exact lexNumber_ne_eof
    · split
      · split <;> simp
      · split
        · simp
        · split
          · exact lexCharBody_ne_eof s
          · split
            · split <;> simp
            · exact lexOpOrError_ne_eof

theorem lexOne_rest_length_lt {afterDot : Bool} {c : Char}
    {s : List Char} :
    (lexOne afterDot (c :: s)).2.length < (c :: s).length := by
  simp only [lexOne]
  split
  · rename_i h
    have hrest : ∃ rest', s = '"' :: rest' := by
      cases s with
      | nil => simp at h
      | cons d s =>
          simp at h
          obtain ⟨-, hd⟩ := h
          exact ⟨s, by rw [← hd]⟩
    obtain ⟨rest', rfl⟩ := hrest
    have hle := scanStringBody_rest_length_le rest'
    dsimp only
    simp at hle ⊢; omega
  · split
    · rename_i h
      exact lexNumber_rest_length_lt (by
        simp [isDigitC] at h ⊢; omega)
    · split
      · rename_i h1 h2
        have hdrop := dropWhile_length_le isWordC (c :: s)
        have hhead : isWordC c := by
          have h2' : isAlphaC c = true ∨ c = '_' := by
            simpa using h2
          cases h2' with
          | inl h => simp [isWordC, h]
          | inr h => simp [isWordC, h]
        have : ((c :: s).dropWhile isWordC).length ≤ s.length := by
          rw [List.dropWhile_cons_of_pos hhead]
          exact dropWhile_length_le isWordC s
        simp at this ⊢; omega
      · split
        · have hle := scanStringBody_rest_length_le s
          dsimp only
          simp at hle ⊢; omega
        · split
          · have hle := lexCharBody_rest_length_le s
            simp at hle ⊢; omega
          · split
            · split
              · have hle := dropWhile_length_le isWordC s
                simp at hle ⊢; omega
              · simp
            · exact lexOpOrError_rest_length_lt

theorem skipTriviaFuel_length_le :
    ∀ (fuel : Nat) (s : List Char),
      (skipTriviaFuel fuel s).length ≤ s.length := by
  intro fuel
  induction fuel with
  | zero => intro s; simp [skipTriviaFuel]
  | succ fuel ih =>
      intro s
      cases s with
      | nil => simp [skipTriviaFuel]
      | cons c s =>
          simp only [skipTriviaFuel]
          split
          · have := ih s; simp at this ⊢; omega
          · split
            · split
              · rename_i rest
                have h1 := ih (rest.dropWhile (· != '\n'))
                have h2 := dropWhile_length_le (· != '\n') rest
                simp at h1 h2 ⊢; omega
              · rename_i rest
                have h1 := ih (dropBlockComment rest)
                have h2 := dropBlockComment_length_le rest
                simp at h1 h2 ⊢; omega
              · simp
            · simp

theorem skipTrivia_length_le (s : List Char) :
    (skipTrivia s).length ≤ s.length :=
  skipTriviaFuel_length_le _ s

/-- Lexing a whole input: skip trivia, take one token,
    repeat, remembering whether the previous token was `.`
    for the tuple-index number rule.  Fuel-bounded; the
    wrapper supplies more fuel than the input length. -/
def lexFuel : Nat → Bool → List Char → List FrontTok
  | 0, _, _ => [FrontTok.eof]
  | fuel + 1, afterDot, s =>
      match skipTrivia s with
      | [] => [FrontTok.eof]
      | c :: rest =>
          let (t, rest') := lexOne afterDot (c :: rest)
          t :: lexFuel fuel (t = FrontTok.op ".") rest'

def lexChars (s : List Char) : List FrontTok :=
  lexFuel (s.length + 1) false s

def lexSource (s : String) : List FrontTok :=
  lexChars s.toList

/-- Totality: with more fuel than the input length, lexing
    always finishes with exactly one EOF sentinel, at the
    end.  Every step consumes at least one character. -/
theorem lexFuel_total {fuel : Nat} {afterDot : Bool}
    {s : List Char} (hfuel : s.length < fuel) :
    ∃ toks, lexFuel fuel afterDot s = toks ++ [FrontTok.eof] ∧
      FrontTok.eof ∉ toks := by
  induction fuel generalizing afterDot s with
  | zero => omega
  | succ fuel ih =>
      simp only [lexFuel]
      split
      · exact ⟨[], rfl, by simp⟩
      · rename_i c rest heq
        have hskip : (c :: rest).length ≤ s.length := by
          rw [← heq]; exact skipTrivia_length_le s
        have hlt := lexOne_rest_length_lt
          (afterDot := afterDot) (c := c) (s := rest)
        have hrest : (lexOne afterDot (c :: rest)).2.length <
            fuel := by
          simp at hskip hlt; omega
        obtain ⟨toks, htoks, hneof⟩ :=
          ih (afterDot := (lexOne afterDot (c :: rest)).1 =
            FrontTok.op ".") hrest
        refine ⟨(lexOne afterDot (c :: rest)).1 :: toks, ?_, ?_⟩
        · rw [htoks]; simp
        · simp only [List.mem_cons, not_or]
          exact ⟨fun h => lexOne_ne_eof h.symm, hneof⟩

theorem lexChars_total (s : List Char) :
    ∃ toks, lexChars s = toks ++ [FrontTok.eof] ∧
      FrontTok.eof ∉ toks :=
  lexFuel_total (by simp [lexChars])

/-- Determinism: tokenisation is a function, so two
    tokenisations of one input agree.  (The maximal-munch
    specification of Verbatim determines the same unique
    answer; here uniqueness is by construction and the
    longest-match lemmas below pin the rules.) -/
theorem lexChars_deterministic {s : List Char}
    {toks1 toks2 : List FrontTok}
    (h1 : lexChars s = toks1) (h2 : lexChars s = toks2) :
    toks1 = toks2 := h1.symm.trans h2

/-- Maximal munch for words: a word run is consumed whole,
    so a keyword is recognised only as a complete word —
    `pulsex` is one identifier, never `pulse` + `x`. -/
theorem takeWhile_word_append {w rest : List Char}
    (hw : ∀ c ∈ w, isWordC c)
    (hrest : ∀ c, rest.head? = some c → ¬isWordC c) :
    (w ++ rest).takeWhile isWordC = w := by
  induction w with
  | nil =>
      cases rest with
      | nil => rfl
      | cons c rest =>
          have hc := hrest c rfl
          simp [List.takeWhile_cons_of_neg hc]
  | cons c w ih =>
      have hc : isWordC c := hw c (by simp)
      have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem c hx))
      simp [List.takeWhile_cons_of_pos hc, ih']

theorem dropWhile_word_append {w rest : List Char}
    (hw : ∀ c ∈ w, isWordC c)
    (hrest : ∀ c, rest.head? = some c → ¬isWordC c) :
    (w ++ rest).dropWhile isWordC = rest := by
  induction w with
  | nil =>
      cases rest with
      | nil => rfl
      | cons c rest =>
          have hc := hrest c rfl
          simp [List.dropWhile_cons_of_neg hc]
  | cons c w ih =>
      have hc : isWordC c := hw c (by simp)
      have ih' := ih (fun x hx => hw x (List.mem_cons_of_mem c hx))
      simp [List.dropWhile_cons_of_pos hc, ih']

/-- A complete word followed by a non-word character lexes as
    one token: a keyword exactly when the word is in the
    table, an identifier otherwise. -/
theorem lexOne_word {afterDot : Bool} {c : Char}
    {w rest : List Char}
    (hc : isAlphaC c ∨ c = '_')
    (hw : ∀ x ∈ w, isWordC x)
    (hrest : ∀ x, rest.head? = some x → ¬isWordC x)
    (hnotf : ¬(c = 'f' ∧ w = [] ∧
      rest.head? = some '"')) :
    lexOne afterDot ((c :: w) ++ rest) =
      (if frontKeywords.contains (String.ofList (c :: w)) then
         FrontTok.keyword (String.ofList (c :: w))
       else FrontTok.ident (String.ofList (c :: w)), rest) := by
  have hword : ∀ x ∈ c :: w, isWordC x := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h =>
        subst h
        cases hc with
        | inl h => simp [isWordC, h]
        | inr h => simp [isWordC, h]
    | inr h => exact hw x h
  have htake := takeWhile_word_append (w := c :: w) hword hrest
  have hdrop := dropWhile_word_append (w := c :: w) hword hrest
  have hhead : ((c :: w) ++ rest) = c :: (w ++ rest) := rfl
  rw [hhead]
  simp only [lexOne]
  split
  · rename_i h
    simp at h
    obtain ⟨hcf, hhead'⟩ := h
    exfalso
    apply hnotf
    refine ⟨hcf, ?_, ?_⟩
    · cases w with
      | nil => rfl
      | cons d w =>
          simp at hhead'
          have hd : isWordC d := hw d (by simp)
          rw [hhead'] at hd
          simp [isWordC, isAlphaC, isDigitC] at hd
    · cases w with
      | nil => simpa using hhead'
      | cons d w =>
          simp at hhead'
          have hd : isWordC d := hw d (by simp)
          rw [hhead'] at hd
          simp [isWordC, isAlphaC, isDigitC] at hd
  · split
    · rename_i h
      exfalso
      cases hc with
      | inl hα =>
          simp [isAlphaC, isDigitC] at h hα
          omega
      | inr h_ =>
          subst h_
          simp [isDigitC] at h
    · split
      · rw [show (c :: (w ++ rest)) = (c :: w) ++ rest from rfl,
          htake, hdrop]
      · rename_i h1 h2
        exfalso
        apply h2
        cases hc with
        | inl hα => simp [hα]
        | inr h_ => simp [h_]

/-- The keyword table has exactly the real lexer's 83 words,
    and every keyword is a word-character string starting
    with a letter, so the word rule can produce it. -/
theorem frontKeywords_length : frontKeywords.length = 83 := rfl

theorem frontKeywords_all_word :
    frontKeywords.all (fun s =>
      s.toList.all isWordC && !s.isEmpty) = true := by decide

/-- Longest match for operators: three characters beat two,
    two beat one. -/
theorem lexOne_shift_assign (rest : List Char) :
    lexOne false ('<' :: '<' :: '=' :: rest) =
      (FrontTok.op "<<=", rest) ∧
    lexOne false ('>' :: '>' :: '=' :: rest) =
      (FrontTok.op ">>=", rest) := ⟨rfl, rfl⟩

theorem lexOne_two_char_ops (rest : List Char) :
    lexOne false ('-' :: '>' :: rest) = (FrontTok.op "->", rest) ∧
    lexOne false ('=' :: '>' :: rest) = (FrontTok.op "=>", rest) ∧
    lexOne false ('=' :: '=' :: rest) = (FrontTok.op "==", rest) ∧
    lexOne false ('!' :: '=' :: rest) = (FrontTok.op "!=", rest) ∧
    lexOne false ('<' :: '=' :: rest) = (FrontTok.op "<=", rest) ∧
    lexOne false ('<' :: '<' :: ' ' :: rest) =
      (FrontTok.op "<<", ' ' :: rest) ∧
    lexOne false ('&' :: '&' :: rest) = (FrontTok.op "&&", rest) ∧
    lexOne false ('|' :: '|' :: rest) = (FrontTok.op "||", rest) ∧
    lexOne false ('|' :: '>' :: rest) = (FrontTok.op "|>", rest) ∧
    lexOne false ('.' :: '.' :: rest) = (FrontTok.op "..", rest) ∧
    lexOne false (':' :: ':' :: rest) = (FrontTok.op "::", rest) ∧
    lexOne false ('+' :: '=' :: rest) = (FrontTok.op "+=", rest) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `~link` is one token; `~linkx` is `~` then an identifier,
    because the word after `~` is read maximally first. -/
example : lexSource "~link \"std\"" =
    [FrontTok.link, FrontTok.stringLit "std", FrontTok.eof] := by
  decide

example : lexSource "~linkx" =
    [FrontTok.op "~", FrontTok.ident "linkx", FrontTok.eof] := by
  decide

/-- Keywords versus identifiers, by complete word. -/
example : lexSource "pulse pulsex mut_ref mut_ref2" =
    [FrontTok.keyword "pulse", FrontTok.ident "pulsex",
     FrontTok.keyword "mut_ref", FrontTok.ident "mut_ref2",
     FrontTok.eof] := by decide

/-- Numbers: underscores, hex/binary normalisation, float,
    exponent, suffixes, the legacy `f`, and the boundary rule
    that keeps `42u8x` from eating the suffix. -/
example : lexSource "1_000 0xFF 0b1010 3.14 1e-9 255u8 1.5f32 2f" =
    [FrontTok.intLit "1000" "", FrontTok.intLit "255" "",
     FrontTok.intLit "10" "", FrontTok.floatLit "3.14" "",
     FrontTok.floatLit "1e-9" "", FrontTok.intLit "255" "u8",
     FrontTok.floatLit "1.5" "f32", FrontTok.floatLit "2f" "",
     FrontTok.eof] := by decide

example : lexSource "42u8x 5 e" =
    [FrontTok.intLit "42" "", FrontTok.ident "u8x",
     FrontTok.intLit "5" "", FrontTok.ident "e",
     FrontTok.eof] := by decide

/-- The after-dot tuple-index rule and the range operator:
    neither merges into a float. -/
example : lexSource "t.0.0 1..10" =
    [FrontTok.ident "t", FrontTok.op ".", FrontTok.intLit "0" "",
     FrontTok.op ".", FrontTok.intLit "0" "",
     FrontTok.intLit "1" "", FrontTok.op "..",
     FrontTok.intLit "10" "", FrontTok.eof] := by decide

/-- Strings with escapes, an f-string, and char literals. -/
example : lexSource "\"a\\n\\x41\\u{42}\" f\"hi {name}\" 'a' '\\n'" =
    [FrontTok.stringLit "a\nAB", FrontTok.fstringLit "hi {name}",
     FrontTok.charLit 97, FrontTok.charLit 10,
     FrontTok.eof] := by decide

/-- Comments and whitespace are trivia; an unterminated block
    comment consumes to end of input. -/
example : lexSource "a // note\n/* block */ b" =
    [FrontTok.ident "a", FrontTok.ident "b", FrontTok.eof] := by
  decide

example : lexSource "a /* never closed" =
    [FrontTok.ident "a", FrontTok.eof] := by decide

/-- An unexpected character is the error token, and lexing
    continues after it. -/
example : lexSource "a # b" =
    [FrontTok.ident "a", FrontTok.error '#', FrontTok.ident "b",
     FrontTok.eof] := by decide

/-- Every operator/punctuation spelling the real lexer emits. -/
def frontOpSpellings : List String :=
  ["<<=", ">>=", "+=", "->", "-=", "*=", "/=", "%=", "==",
   "=>", "!=", "<=", "<<", ">=", ">>", "&&", "&=", "^=",
   "|>", "||", "|=", "..", "::", "+", "-", "*", "/", "%",
   "=", "!", "<", ">", "&", "^", ".", ":", "|", "?", "(",
   ")", "{", "}", "[", "]", ",", ";", "@", "~"]

/-- Canonical spelling of a token, for printing. -/
def tokSpelling : FrontTok → List Char
  | FrontTok.ident s => s.toList
  | FrontTok.keyword s => s.toList
  | FrontTok.intLit s sfx => s.toList ++ sfx.toList
  | FrontTok.floatLit s sfx => s.toList ++ sfx.toList
  | FrontTok.stringLit s => '"' :: s.toList ++ ['"']
  | FrontTok.fstringLit s => 'f' :: '"' :: s.toList ++ ['"']
  | FrontTok.charLit n => '\'' :: [Char.ofNat n, '\'']
  | FrontTok.op s => s.toList
  | FrontTok.link => "~link".toList
  | FrontTok.error c => [c]
  | FrontTok.eof => []

/-- Tokens with a canonical spelling that re-lexes to
    itself: the separability condition of the invertibility
    theorem.  Floats, f-strings, char literals and errors are
    excluded (their spellings are not canonical here). -/
def CanonicalTok : FrontTok → Prop
  | FrontTok.ident s =>
      s ≠ "" ∧ (∀ c ∈ s.toList, isWordC c) ∧
      (∀ c, s.toList.head? = some c → isAlphaC c ∨ c = '_') ∧
      ¬frontKeywords.contains s
  | FrontTok.keyword s => frontKeywords.contains s
  | FrontTok.intLit s sfx =>
      sfx = "" ∧ s ≠ "" ∧ ∀ c ∈ s.toList, isDigitC c
  | FrontTok.op s => s ∈ frontOpSpellings
  | FrontTok.stringLit s =>
      ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\'
  | FrontTok.link => True
  | _ => False

/-- Print tokens separated by one space. -/
def printToks : List FrontTok → List Char
  | [] => []
  | [t] => tokSpelling t
  | t :: u :: ts => tokSpelling t ++ ' ' :: printToks (u :: ts)

theorem skipTrivia_space (s : List Char) :
    skipTrivia (' ' :: s) = skipTrivia s := by
  simp [skipTrivia, skipTriviaFuel, isWsC]

theorem lexFuel_space (fuel : Nat) (afterDot : Bool)
    (s : List Char) :
    lexFuel fuel afterDot (' ' :: s) =
      lexFuel fuel afterDot s := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [lexFuel, skipTrivia_space]

theorem skipTrivia_eq_self {c : Char} {rest : List Char}
    (hws : ¬isWsC c)
    (hcomment : ¬(c = '/' ∧
      (rest.head? = some '/' ∨ rest.head? = some '*'))) :
    skipTrivia (c :: rest) = c :: rest := by
  by_cases hc : c = '/'
  · subst hc
    cases rest with
    | nil => simp [skipTrivia, skipTriviaFuel, hws]
    | cons d rest =>
        by_cases hd : d = '/' ∨ d = '*'
        · exfalso
          apply hcomment
          refine ⟨rfl, ?_⟩
          cases hd with
          | inl h => left; simp [h]
          | inr h => right; simp [h]
        · have h1 : d ≠ '/' := fun h => hd (Or.inl h)
          have h2 : d ≠ '*' := fun h => hd (Or.inr h)
          simp [skipTrivia, skipTriviaFuel, hws, h1, h2]
  · simp [skipTrivia, skipTriviaFuel, hws, hc]

theorem digitRun_append {ds rest : List Char}
    (hds : ∀ c ∈ ds, isDigitC c)
    (hrest : ∀ c, rest.head? = some c →
      ¬isDigitC c ∧ ¬(c = '_' ∧
        ∃ d, rest.tail.head? = some d ∧ isDigitC d)) :
    digitRun (ds ++ rest) = (ds, rest) := by
  induction ds with
  | nil =>
      cases rest with
      | nil => rfl
      | cons c rest =>
          have hc := hrest c rfl
          by_cases hu : c = '_'
          · subst hu
            cases rest with
            | nil => simp [digitRun, show isDigitC '_' = false from rfl]
            | cons d rest =>
                by_cases hd : isDigitC d
                · exfalso
                  exact hc.2 ⟨rfl, d, rfl, hd⟩
                · simp [digitRun, hd,
                    show isDigitC '_' = false from rfl]
          · simp [digitRun, hc.1, hu]
  | cons c ds ih =>
      have hc : isDigitC c := hds c (by simp)
      have ih' := ih (fun x hx => hds x (List.mem_cons_of_mem c hx))
      simp [digitRun, hc, ih']

theorem scanStringFuel_append_quote :
    ∀ (fuel : Nat) (chars sep : List Char),
      chars.length < fuel →
      (∀ c ∈ chars, c ≠ '"' ∧ c ≠ '\\') →
      scanStringFuel fuel (chars ++ '"' :: sep) =
        (String.ofList chars, sep) := by
  intro fuel
  induction fuel with
  | zero => intro chars sep h; omega
  | succ fuel ih =>
      intro chars sep hfuel hchars
      cases chars with
      | nil => simp [scanStringFuel]
      | cons c chars =>
          have hc := hchars c (by simp)
          have ih' := ih chars sep (by simp at hfuel; omega)
            (fun x hx => hchars x (List.mem_cons_of_mem c hx))
          simp [scanStringFuel, hc.1, hc.2, ih', String.ofList_cons]

theorem lexSuffix_space (s : List Char) :
    lexSuffix (' ' :: s) = ("", ' ' :: s) := by
  unfold lexSuffix lexSuffixGo frontSuffixes
  rfl

theorem lexSuffix_nil : lexSuffix [] = ("", []) := by
  unfold lexSuffix lexSuffixGo frontSuffixes
  rfl

theorem frontKeywords_all_alpha_head :
    frontKeywords.all (fun s =>
      match s.toList with
      | c :: _ => isAlphaC c
      | [] => false) = true := by decide

/-- One canonical token, followed by a separator (end of
    input or a space), lexes back to itself. -/
theorem lexOne_spelling {t : FrontTok} {sep : List Char}
    (hcanon : CanonicalTok t)
    (hsep : sep = [] ∨ ∃ rest, sep = ' ' :: rest)
    (afterDot : Bool) :
    lexOne afterDot (tokSpelling t ++ sep) = (t, sep) := by
  have hsep_head : ∀ c, sep.head? = some c → ¬isWordC c := by
    intro c hc
    cases hsep with
    | inl h => rw [h] at hc; cases hc
    | inr h =>
        obtain ⟨rest, rfl⟩ := h
        simp at hc
        subst hc
        decide
  cases t with
  | ident s =>
      obtain ⟨hne, hword, hhead, hnotkw⟩ := hcanon
      cases hs : s.toList with
      | nil =>
          exfalso; apply hne
          have := congrArg String.ofList hs
          simpa using this
      | cons c w =>
          have hc : isAlphaC c ∨ c = '_' := hhead c (by rw [hs]; rfl)
          have hw : ∀ x ∈ w, isWordC x := by
            intro x hx
            apply hword
            rw [hs]; exact List.mem_cons_of_mem c hx
          have hnotf : ¬(c = 'f' ∧ w = [] ∧
              sep.head? = some '"') := by
            rintro ⟨-, -, hsep'⟩
            cases hsep with
            | inl h => rw [h] at hsep'; cases hsep'
            | inr h =>
                obtain ⟨rest, rfl⟩ := h
                simp at hsep' 
          have h := lexOne_word (afterDot := afterDot) (c := c) (w := w) (rest := sep)
            hc hw hsep_head hnotf
          simp only [tokSpelling, hs]
          rw [show (c :: w) ++ sep = (c :: w) ++ sep from rfl]
          have hof : String.ofList (c :: w) = s := by
            rw [← hs]; simp
          rw [hof] at h
          have hnotmem : s ∉ frontKeywords := by
            simpa using hnotkw
          simp [hnotmem] at h
          exact h
  | keyword s =>
      have hcontains : frontKeywords.contains s := hcanon
      have hall := List.all_eq_true.mp frontKeywords_all_word s
        (List.contains_iff_mem.mp hcontains)
      simp only [Bool.and_eq_true, List.all_eq_true] at hall
      obtain ⟨hword_all, hne⟩ := hall
      have hhead_all := List.all_eq_true.mp
        frontKeywords_all_alpha_head s
        (List.contains_iff_mem.mp hcontains)
      cases hs : s.toList with
      | nil =>
          exfalso
          have hs0 : s = "" := by
            have := congrArg String.ofList hs
            simpa using this
          subst hs0
          simp [frontKeywords] at hcontains
      | cons c w =>
          have hc : isAlphaC c := by
            rw [hs] at hhead_all; exact hhead_all
          have hw : ∀ x ∈ w, isWordC x := by
            intro x hx
            exact hword_all x (by rw [hs]; exact List.mem_cons_of_mem c hx)
          have hnotf : ¬(c = 'f' ∧ w = [] ∧
              sep.head? = some '"') := by
            rintro ⟨-, -, hsep'⟩
            cases hsep with
            | inl h => rw [h] at hsep'; cases hsep'
            | inr h =>
                obtain ⟨rest, rfl⟩ := h
                simp at hsep' 
          have h := lexOne_word (afterDot := afterDot) (c := c) (w := w) (rest := sep)
            (Or.inl hc) hw hsep_head hnotf
          simp only [tokSpelling, hs]
          have hof : String.ofList (c :: w) = s := by
            rw [← hs]; simp
          rw [hof] at h
          have hmem : s ∈ frontKeywords :=
            List.contains_iff_mem.mp hcontains
          simp [hmem] at h
          exact h
  | intLit s sfx =>
      obtain ⟨rfl, hne, hdigits⟩ := hcanon
      cases hs : s.toList with
      | nil =>
          exfalso; apply hne
          have := congrArg String.ofList hs
          simpa using this
      | cons c ds =>
          have hc : isDigitC c := hdigits c (by rw [hs]; simp)
          have hds : ∀ x ∈ c :: ds, isDigitC x := by
            intro x hx; rw [← hs] at hx; exact hdigits x hx
          have hrest : ∀ x, sep.head? = some x →
              ¬isDigitC x ∧ ¬(x = '_' ∧
                ∃ d, sep.tail.head? = some d ∧ isDigitC d) := by
            intro x hx
            constructor
            · have := hsep_head x hx
              intro hd
              apply this
              simp [isWordC, hd]
            · rintro ⟨rfl, -⟩
              have := hsep_head '_' hx
              simp [isWordC] at this
          have hrun := digitRun_append (ds := c :: ds) hds hrest
          simp only [tokSpelling, hs, String.toList_empty,
            List.append_nil]
          have hof : String.ofList (c :: ds) = s := by
            rw [← hs]; simp
          have hf : ¬(c = 'f' ∧ (ds ++ sep).head? = some '"') := by
            rintro ⟨rfl, -⟩
            simp [isDigitC] at hc
          rw [show (c :: ds) ++ sep = c :: (ds ++ sep) from rfl]
          simp only [lexOne, if_neg hf, if_pos hc]
          have hfrac : lexFraction sep = ("", false, sep) := by
            cases hsep with
            | inl h => rw [h]; rfl
            | inr h =>
                obtain ⟨rest, rfl⟩ := h; rfl
          have hexp : lexExponent sep = ("", false, sep) := by
            cases hsep with
            | inl h => rw [h]; rfl
            | inr h =>
                obtain ⟨rest, rfl⟩ := h; rfl
          have hsfx : lexSuffixOrLegacy sep =
              ("", "", false, sep) := by
            cases hsep with
            | inl h => rw [h]; simp [lexSuffixOrLegacy, lexSuffix_nil]
            | inr h =>
                obtain ⟨rest, rfl⟩ := h
                simp [lexSuffixOrLegacy, lexSuffix_space]
          have hdec : lexDecimal (c :: (ds ++ sep)) =
              (FrontTok.intLit s "", sep) := by
            unfold lexDecimal
            have hrun' : digitRun (c :: (ds ++ sep)) =
                (c :: ds, sep) := hrun
            rw [hrun']
            dsimp only
            rw [hfrac, hexp, hsfx]
            simp [hof]
          have hcf : c ≠ 'f' := by
            intro h; subst h; simp [isDigitC] at hc
          by_cases had : afterDot
          · subst had
            have hrun' : digitRun (c :: (ds ++ sep)) =
                (c :: ds, sep) := hrun
            simp [lexNumber, hrun', hof, hcf]
          · have hnum : lexNumber afterDot (c :: (ds ++ sep)) =
                lexDecimal (c :: (ds ++ sep)) := by
              have had' : afterDot = false := by
                cases afterDot with
                | false => rfl
                | true => exact absurd rfl had
              subst had'
              unfold lexNumber
              dsimp only
              cases ds with
              | nil =>
                  cases hsep with
                  | inl h =>
                      rw [h]
                      by_cases hc0 : c = '0'
                      · subst hc0; rfl
                      · simp [hc0]
                  | inr h =>
                      obtain ⟨rest, rfl⟩ := h
                      by_cases hc0 : c = '0'
                      · subst hc0; rfl
                      · simp [hc0]
              | cons d ds =>
                  have hd : isDigitC d :=
                    hdigits d (by rw [hs]; simp)
                  by_cases hc0 : c = '0'
                  · subst hc0
                    have hdx : d ≠ 'x' ∧ d ≠ 'X' ∧ d ≠ 'b' ∧
                        d ≠ 'B' := by
                      simp [isDigitC] at hd
                      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
                        rw [h] at hd <;> simp at hd
                    simp [hdx.1, hdx.2.1, hdx.2.2.1, hdx.2.2.2]
                  · simp [hc0]
            rw [hnum, hdec]
            simp [hcf]
  | floatLit s sfx => cases hcanon
  | stringLit s =>
      have hchars := hcanon
      simp only [tokSpelling]
      have hscan : scanStringBody (s.toList ++ '"' :: sep) =
          (s, sep) := by
        unfold scanStringBody
        have h := scanStringFuel_append_quote
          ((s.toList ++ '"' :: sep).length + 1) s.toList sep
          (by simp; omega) hchars
        simpa using h
      show lexOne afterDot (('"' :: s.toList ++ ['"']) ++ sep) = _
      rw [show ('"' :: s.toList ++ ['"']) ++ sep =
          '"' :: (s.toList ++ '"' :: sep) by simp [List.append_assoc]]
      simp only [lexOne]
      split
      · rename_i h; simp at h
      · split
        · rename_i h; simp [isDigitC] at h
        · split
          · rename_i h1 h2; simp [isAlphaC] at h2
          · split
            · rw [hscan]
            · rename_i h1 h2 h3 h4
              exfalso; exact h4 trivial
  | fstringLit s => cases hcanon
  | charLit n => cases hcanon
  | op s =>
      have hmem : s ∈ frontOpSpellings := hcanon
      simp only [frontOpSpellings, List.mem_cons,
        List.mem_singleton,
        List.not_mem_nil, or_false] at hmem
      cases hsep with
      | inl hsep' =>
          rw [hsep']
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      | inr hsep' =>
          obtain ⟨rest, rfl⟩ := hsep'
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | link =>
      simp only [tokSpelling]
      show lexOne afterDot ("~link".toList ++ sep) = _
      have htake : ("link".toList ++ sep).takeWhile isWordC =
          "link".toList :=
        takeWhile_word_append (by decide) hsep_head
      have hdrop : ("link".toList ++ sep).dropWhile isWordC =
          sep :=
        dropWhile_word_append (by decide) hsep_head
      show lexOne afterDot ('~' :: ("link".toList ++ sep)) = _
      have htake' : List.takeWhile isWordC
            ('l' :: 'i' :: 'n' :: 'k' :: sep) = "link".toList :=
        htake
      have hdrop' : List.dropWhile isWordC
            ('l' :: 'i' :: 'n' :: 'k' :: sep) = sep := hdrop
      simp [lexOne, htake', hdrop',
        show isDigitC '~' = false from rfl,
        show isAlphaC '~' = false from rfl]
  | error c => cases hcanon
  | eof => cases hcanon

theorem word_not_ws {c : Char} (h : isWordC c) : ¬isWsC c := by
  intro hws
  unfold isWsC at hws
  simp at hws
  rcases hws with ((((rfl | rfl) | rfl) | rfl) | h11) | h12 <;>
    simp_all [isWordC, isAlphaC, isDigitC] <;> omega

theorem word_ne_slash {c : Char} (h : isWordC c) : c ≠ '/' := by
  intro hc; subst hc
  simp [isWordC, isAlphaC, isDigitC] at h

theorem digit_not_ws {c : Char} (h : isDigitC c) : ¬isWsC c :=
  word_not_ws (by simp [isWordC, h])

theorem digit_ne_slash {c : Char} (h : isDigitC c) : c ≠ '/' := by
  intro hc; subst hc
  simp [isDigitC] at h

/-- A canonical spelling is never trivia and never starts a
    comment, so skipping trivia leaves it in place. -/
theorem canonical_spelling_skip {t : FrontTok} {sep : List Char}
    (hcanon : CanonicalTok t)
    (hsep : sep = [] ∨ ∃ rest, sep = ' ' :: rest) :
    skipTrivia (tokSpelling t ++ sep) = tokSpelling t ++ sep := by
  cases t with
  | ident s =>
      obtain ⟨hne, hword, -, -⟩ := hcanon
      cases hs : s.toList with
      | nil =>
          exfalso; apply hne
          have := congrArg String.ofList hs
          simpa using this
      | cons c w =>
          have hc : isWordC c := hword c (by rw [hs]; simp)
          simp only [tokSpelling, hs]
          show skipTrivia ((c :: w) ++ sep) = (c :: w) ++ sep
          rw [show (c :: w) ++ sep = c :: (w ++ sep) from rfl]
          apply skipTrivia_eq_self (word_not_ws hc)
          rintro ⟨hslash, -⟩
          exact word_ne_slash hc hslash
  | keyword s =>
      have hall := List.all_eq_true.mp frontKeywords_all_word s
        (List.contains_iff_mem.mp hcanon)
      simp only [Bool.and_eq_true, List.all_eq_true] at hall
      cases hs : s.toList with
      | nil =>
          exfalso
          have hs0 : s = "" := by
            have := congrArg String.ofList hs
            simpa using this
          subst hs0
          exact absurd hcanon (by decide : ¬frontKeywords.contains "")
      | cons c w =>
          have hc : isWordC c :=
            hall.1 c (by rw [hs]; simp)
          simp only [tokSpelling, hs]
          show skipTrivia ((c :: w) ++ sep) = (c :: w) ++ sep
          rw [show (c :: w) ++ sep = c :: (w ++ sep) from rfl]
          apply skipTrivia_eq_self (word_not_ws hc)
          rintro ⟨hslash, -⟩
          exact word_ne_slash hc hslash
  | intLit s sfx =>
      obtain ⟨rfl, hne, hdigits⟩ := hcanon
      cases hs : s.toList with
      | nil =>
          exfalso; apply hne
          have := congrArg String.ofList hs
          simpa using this
      | cons c ds =>
          have hc : isDigitC c := hdigits c (by rw [hs]; simp)
          simp only [tokSpelling, hs, String.toList_empty,
            List.append_nil]
          show skipTrivia ((c :: ds) ++ sep) = (c :: ds) ++ sep
          rw [show (c :: ds) ++ sep = c :: (ds ++ sep) from rfl]
          apply skipTrivia_eq_self (digit_not_ws hc)
          rintro ⟨hslash, -⟩
          exact digit_ne_slash hc hslash
  | floatLit s sfx => cases hcanon
  | stringLit s =>
      show skipTrivia (('"' :: s.toList ++ ['"']) ++ sep) = _
      rw [show ('"' :: s.toList ++ ['"']) ++ sep =
          '"' :: (s.toList ++ ['"'] ++ sep) by
        simp [List.append_assoc]]
      apply skipTrivia_eq_self (by decide)
      rintro ⟨hslash, -⟩
      cases hslash
  | fstringLit s => cases hcanon
  | charLit n => cases hcanon
  | op s =>
      have hmem : s ∈ frontOpSpellings := hcanon
      simp only [frontOpSpellings, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      cases hsep with
      | inl hsep' =>
          rw [hsep']
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [tokSpelling, skipTrivia, skipTriviaFuel, isWsC]
      | inr hsep' =>
          obtain ⟨rest, rfl⟩ := hsep'
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [tokSpelling, skipTrivia, skipTriviaFuel, isWsC]
  | link =>
      show skipTrivia ("~link".toList ++ sep) = _
      rw [show "~link".toList ++ sep =
          '~' :: ("link".toList ++ sep) from rfl]
      apply skipTrivia_eq_self (by decide)
      rintro ⟨hslash, -⟩
      cases hslash
  | error c => cases hcanon
  | eof => cases hcanon

/-- Separator after a token when more tokens follow. -/
def tokSep (toks : List FrontTok) : List Char :=
  match toks with
  | [] => []
  | _ :: _ => ' ' :: printToks toks

/-- Invertibility on canonical tokens: printing a token
    sequence with space separators and re-lexing returns the
    same sequence (plus the EOF sentinel).  This is the
    ZipLex invertibility property, for the canonical fragment
    above; arbitrary source text is not invertible, because
    trivia and non-canonical spellings are lost. -/
theorem lexFuel_printToks :
    ∀ (fuel : Nat) (afterDot : Bool) (toks : List FrontTok),
      (∀ t ∈ toks, CanonicalTok t) →
      toks.length < fuel →
      lexFuel fuel afterDot (printToks toks) =
        toks ++ [FrontTok.eof] := by
  intro fuel
  induction fuel with
  | zero => intro afterDot toks _ h; omega
  | succ fuel ih =>
      intro afterDot toks hcanon hfuel
      cases toks with
      | nil => simp [printToks, lexFuel, skipTrivia, skipTriviaFuel]
      | cons t toks =>
          have ht : CanonicalTok t := hcanon t (by simp)
          have hts : ∀ x ∈ toks, CanonicalTok x :=
            fun x hx => hcanon x (List.mem_cons_of_mem t hx)
          have hprint : printToks (t :: toks) =
              tokSpelling t ++ tokSep toks := by
            cases toks with
            | nil => simp [printToks, tokSep]
            | cons u toks => simp [printToks, tokSep]
          have hsep : tokSep toks = [] ∨
              ∃ rest, tokSep toks = ' ' :: rest := by
            cases toks with
            | nil => exact Or.inl rfl
            | cons u toks =>
                exact Or.inr ⟨printToks (u :: toks), rfl⟩
          have hlex := lexOne_spelling (t := t)
            (sep := tokSep toks) ht hsep afterDot
          have hspell_ne : tokSpelling t ≠ [] := by
            cases t with
            | ident s =>
                obtain ⟨hne, -⟩ := ht
                simp only [tokSpelling, ne_eq]
                intro h
                apply hne
                have := congrArg String.ofList h
                simpa using this
            | keyword s =>
                have hall := List.all_eq_true.mp
                  frontKeywords_all_word s
                  (List.contains_iff_mem.mp ht)
                cases hs : s.toList with
                | nil =>
                    exfalso
                    have hs0 : s = "" := by
                      have := congrArg String.ofList hs
                      simpa using this
                    subst hs0
                    exact absurd ht
                      (by decide : ¬frontKeywords.contains "")
                | cons c w => simp [tokSpelling, hs]
            | intLit s sfx =>
                obtain ⟨rfl, hne, -⟩ := ht
                simp only [tokSpelling, String.toList_empty,
                  List.append_nil, ne_eq]
                intro h
                apply hne
                have := congrArg String.ofList h
                simpa using this
            | floatLit s sfx => cases ht
            | stringLit s => exact List.cons_ne_nil _ _
            | fstringLit s => cases ht
            | charLit n => cases ht
            | op s =>
                have hmem := ht
                simp only [CanonicalTok, frontOpSpellings, List.mem_cons,
                  List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  decide
            | link => simp [tokSpelling]
            | error c => cases ht
            | eof => cases ht
          obtain ⟨c, cs, hcs⟩ : ∃ c cs, tokSpelling t = c :: cs := by
            cases h : tokSpelling t with
            | nil => exact absurd h hspell_ne
            | cons c cs => exact ⟨c, cs, rfl⟩
          have hskip : skipTrivia (printToks (t :: toks)) =
              printToks (t :: toks) := by
            rw [hprint]
            exact canonical_spelling_skip ht hsep
          rw [show lexFuel (fuel + 1) afterDot
                (printToks (t :: toks)) =
              t :: lexFuel fuel (t = FrontTok.op ".")
                (tokSep toks) from by
            simp only [lexFuel, hskip, hprint, hcs]
            rw [show (c :: cs) ++ tokSep toks =
                c :: (cs ++ tokSep toks) from rfl]
            have hskip2 : skipTrivia (c :: (cs ++ tokSep toks)) =
                c :: (cs ++ tokSep toks) := by
              have := hskip
              rw [hprint, hcs] at this
              exact this
            rw [hskip2]
            dsimp only
            have hlex' : lexOne afterDot
                (c :: (cs ++ tokSep toks)) =
                (t, tokSep toks) := by
              have := hlex
              rw [hcs] at this
              exact this
            rw [hlex']]
          cases toks with
          | nil =>
              simp only [List.length_cons, List.length_nil] at hfuel
              cases fuel with
              | zero => omega
              | succ fuel =>
                  simp [lexFuel, skipTrivia, skipTriviaFuel, tokSep]
          | cons u toks =>
              have hrest : lexFuel fuel (t = FrontTok.op ".")
                    (tokSep (u :: toks)) =
                  (u :: toks) ++ [FrontTok.eof] := by
                show lexFuel fuel (t = FrontTok.op ".")
                    (' ' :: printToks (u :: toks)) = _
                rw [lexFuel_space]
                apply ih _ _ hts
                simp at hfuel ⊢; omega
              rw [hrest]
              simp

/-- Expression AST of the grammar fragment. -/
inductive FrontExpr where
  | intLit (n : Nat)
  | floatLit (s : String)
  | stringLit (s : String)
  | var (s : String)
  | unary (op : String) (e : FrontExpr)
  | binary (op : String) (l r : FrontExpr)
  deriving DecidableEq, Repr

/-- Statement AST of the grammar fragment. -/
inductive FrontStmt where
  | shadow (name : String) (init : Option FrontExpr)
  | returnStmt (e : Option FrontExpr)
  | beam (e : FrontExpr)
  | ifStmt (cond : FrontExpr) (thenBody elseBody : List FrontStmt)
  | whileStmt (cond : FrontExpr) (body : List FrontStmt)
  | exprStmt (e : FrontExpr)

/-- One parameter: name, mode qualifier (`""` for plain value
    semantics, or `own`/`ref`/`mut_ref`), type name. -/
structure FrontParam where
  name : String
  mode : String
  ty : String
  deriving DecidableEq, Repr

/-- A `pulse` declaration of the grammar fragment. -/
structure FrontDecl where
  name : String
  params : List FrontParam
  retMode : String
  retTy : String
  body : List FrontStmt

/-- The real parser's precedence table (`token_prec` in
    parser.cpp, `Prec` in parser.hpp): assign 1, pipeline 2,
    or 3, and 4, equality 5, compare 6, range 7, bit-or 8,
    bit-xor 9, bit-and 10, shift 11, add 12, mul 13, unary
    14, call/postfix 15.  Note the real order: `&&` binds
    looser than `==`, and `|` looser than `&` but tighter
    than `..`. -/
def frontPrec (op : String) : Nat :=
  match op with
  | "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" |
    "^=" | "<<=" | ">>=" => 1
  | "|>" => 2
  | "||" => 3
  | "&&" => 4
  | "==" | "!=" => 5
  | "<" | ">" | "<=" | ">=" => 6
  | ".." => 7
  | "|" => 8
  | "^" => 9
  | "&" => 10
  | "<<" | ">>" => 11
  | "+" | "-" => 12
  | "*" | "/" | "%" => 13
  | "(" | "[" | "." | "?" => 15
  | _ => 0

/-- Assignment operators are the only right-associative
    operators (`is_right_assoc` in parser.cpp). -/
def frontAssignOps : List String :=
  ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
   "<<=", ">>="]

def frontRightAssoc (op : String) : Bool :=
  frontAssignOps.contains op

theorem frontRightAssoc_iff (op : String) :
    frontRightAssoc op = true ↔ op ∈ frontAssignOps := by
  simp [frontRightAssoc]

/-- Precedence values, pinned against the real table. -/
theorem frontPrec_table :
    frontPrec "=" = 1 ∧ frontPrec "|>" = 2 ∧
    frontPrec "||" = 3 ∧ frontPrec "&&" = 4 ∧
    frontPrec "==" = 5 ∧ frontPrec "<" = 6 ∧
    frontPrec ".." = 7 ∧ frontPrec "|" = 8 ∧
    frontPrec "^" = 9 ∧ frontPrec "&" = 10 ∧
    frontPrec "<<" = 11 ∧ frontPrec "+" = 12 ∧
    frontPrec "*" = 13 ∧ frontPrec "." = 15 ∧
    frontPrec ";" = 0 := by decide

/-- Decimal text to a natural number, for integer literals. -/
def digitsValue (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- Whether the head token is an infix operator the Pratt
    loop at `minPrec` would consume: the real loop breaks
    when the precedence is `None`, when a left-associative
    operator's precedence is at most `minPrec`, or when a
    right-associative operator's precedence is below it. -/
def frontConsumable (minPrec : Nat) : List FrontTok → Prop
  | FrontTok.op o :: _ =>
      frontPrec o ≠ 0 ∧
      ((frontRightAssoc o = true ∧ minPrec ≤ frontPrec o) ∨
       (frontRightAssoc o = false ∧ minPrec < frontPrec o))
  | _ => False

/- Pratt expression parser, mirroring `parse_expr` /
    `parse_prefix` / `parse_infix` for the fragment: prefix
    unary `-`/`!`/`~` at precedence 14, parentheses, literals
    and identifiers as primaries, and the precedence-climbing
    loop over infix operators.  Postfix call/index/member/`?`
    are not in the fragment.  Fuel-bounded. -/
mutual
def parseExprF : Nat → Nat → List FrontTok →
    Option (FrontExpr × List FrontTok)
  | 0, _, _ => none
  | fuel + 1, minPrec, toks =>
      match toks with
      | FrontTok.intLit s "" :: rest =>
          parseContinueF fuel minPrec
            (FrontExpr.intLit (digitsValue s)) rest
      | FrontTok.floatLit s _ :: rest =>
          parseContinueF fuel minPrec (FrontExpr.floatLit s) rest
      | FrontTok.stringLit s :: rest =>
          parseContinueF fuel minPrec (FrontExpr.stringLit s) rest
      | FrontTok.ident s :: rest =>
          parseContinueF fuel minPrec (FrontExpr.var s) rest
      | FrontTok.op "-" :: rest =>
          match parseExprF fuel 14 rest with
          | some (e, rest') =>
              parseContinueF fuel minPrec
                (FrontExpr.unary "-" e) rest'
          | none => none
      | FrontTok.op "!" :: rest =>
          match parseExprF fuel 14 rest with
          | some (e, rest') =>
              parseContinueF fuel minPrec
                (FrontExpr.unary "!" e) rest'
          | none => none
      | FrontTok.op "~" :: rest =>
          match parseExprF fuel 14 rest with
          | some (e, rest') =>
              parseContinueF fuel minPrec
                (FrontExpr.unary "~" e) rest'
          | none => none
      | FrontTok.op "(" :: rest =>
          match parseExprF fuel 0 rest with
          | some (e, FrontTok.op ")" :: rest') =>
              parseContinueF fuel minPrec e rest'
          | _ => none
      | _ => none

def parseContinueF : Nat → Nat → FrontExpr → List FrontTok →
    Option (FrontExpr × List FrontTok)
  | 0, _, left, toks => some (left, toks)
  | fuel + 1, minPrec, left, toks =>
      match toks with
      | FrontTok.op o :: rest =>
          if frontPrec o = 0 then some (left, toks)
          else if frontRightAssoc o then
            if frontPrec o < minPrec then some (left, toks)
            else
              match parseExprF fuel (frontPrec o - 1) rest with
              | some (rhs, rest') =>
                  parseContinueF fuel minPrec
                    (FrontExpr.binary o left rhs) rest'
              | none => none
          else if frontPrec o ≤ minPrec then some (left, toks)
          else
            match parseExprF fuel (frontPrec o) rest with
            | some (rhs, rest') =>
                parseContinueF fuel minPrec
                  (FrontExpr.binary o left rhs) rest'
            | none => none
      | _ => some (left, toks)
end

/-- Parse a whole expression from a token list, requiring the
    EOF sentinel (or end of list) after it. -/
def parseExprToks (toks : List FrontTok) : Option FrontExpr :=
  match parseExprF (toks.length * 4 + 16) 0 toks with
  | some (e, [FrontTok.eof]) => some e
  | some (e, []) => some e
  | _ => none

/-- Lex then parse an expression: the front-end pipeline. -/
def parseExprSource (s : String) : Option FrontExpr :=
  parseExprToks (lexSource s)

/-- Precedence: `*` binds tighter than `+`, on both sides. -/
example : parseExprSource "1 + 2 * 3" =
    some (FrontExpr.binary "+" (FrontExpr.intLit 1)
      (FrontExpr.binary "*" (FrontExpr.intLit 2)
        (FrontExpr.intLit 3))) := by decide

example : parseExprSource "1 * 2 + 3" =
    some (FrontExpr.binary "+" (FrontExpr.binary "*"
      (FrontExpr.intLit 1) (FrontExpr.intLit 2))
      (FrontExpr.intLit 3)) := by decide

/-- Left associativity of `-`, right associativity of `=`. -/
example : parseExprSource "a - b - c" =
    some (FrontExpr.binary "-" (FrontExpr.binary "-"
      (FrontExpr.var "a") (FrontExpr.var "b"))
      (FrontExpr.var "c")) := by decide

example : parseExprSource "a = b = c" =
    some (FrontExpr.binary "=" (FrontExpr.var "a")
      (FrontExpr.binary "=" (FrontExpr.var "b")
        (FrontExpr.var "c"))) := by decide

/-- The real table's order: `&&` (4) is looser than `==` (5),
    so `a == b && c` groups as `(a == b) && c`; `||` (3) is
    looser than `&&`, and `|>` (2) looser than `||`. -/
example : parseExprSource "a == b && c" =
    some (FrontExpr.binary "&&" (FrontExpr.binary "=="
      (FrontExpr.var "a") (FrontExpr.var "b"))
      (FrontExpr.var "c")) := by decide

example : parseExprSource "a || b && c |> d" =
    some (FrontExpr.binary "|>" (FrontExpr.binary "||"
      (FrontExpr.var "a") (FrontExpr.binary "&&"
        (FrontExpr.var "b") (FrontExpr.var "c")))
      (FrontExpr.var "d")) := by decide

/-- Prefix unary at precedence 14 and parentheses. -/
example : parseExprSource "-x + y" =
    some (FrontExpr.binary "+" (FrontExpr.unary "-"
      (FrontExpr.var "x")) (FrontExpr.var "y")) := by decide

example : parseExprSource "(1 + 2) * 3" =
    some (FrontExpr.binary "*" (FrontExpr.binary "+"
      (FrontExpr.intLit 1) (FrontExpr.intLit 2))
      (FrontExpr.intLit 3)) := by decide

/-- Range and shift/add order from the real table. -/
example : parseExprSource "1 + 2 .. 3 + 4" =
    some (FrontExpr.binary ".." (FrontExpr.binary "+"
      (FrontExpr.intLit 1) (FrontExpr.intLit 2))
      (FrontExpr.binary "+" (FrontExpr.intLit 3)
        (FrontExpr.intLit 4))) := by decide

/-- A malformed expression is rejected, not guessed. -/
example : parseExprSource "1 + " = none := by decide
example : parseExprSource "+ 1" = none := by decide

/-- The Pratt loop stops exactly when the head operator is
    not consumable at the current minimum precedence. -/
theorem parseContinueF_eq_of_not_consumable {fuel minPrec : Nat}
    {e : FrontExpr} {rest : List FrontTok}
    (hfuel : 0 < fuel)
    (hnot : ¬frontConsumable minPrec rest) :
    parseContinueF fuel minPrec e rest = some (e, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      cases rest with
      | nil => rfl
      | cons t rest =>
          cases t with
          | op o =>
              by_cases hprec : frontPrec o = 0
              · simp [parseContinueF, hprec]
              · by_cases hra : frontRightAssoc o
                · by_cases hlt : frontPrec o < minPrec
                  · simp [parseContinueF, hprec, hra, hlt]
                  · exfalso
                    apply hnot
                    exact ⟨hprec, Or.inl ⟨hra, by omega⟩⟩
                · by_cases hle : frontPrec o ≤ minPrec
                  · simp [parseContinueF, hprec, hra, hle]
                  · exfalso
                    apply hnot
                    have hra' : frontRightAssoc o = false := by
                      cases h : frontRightAssoc o with
                      | false => rfl
                      | true => exact absurd h hra
                    exact ⟨hprec, Or.inr ⟨hra', by omega⟩⟩
          | ident s => rfl
          | keyword s => rfl
          | intLit s sfx => rfl
          | floatLit s sfx => rfl
          | stringLit s => rfl
          | fstringLit s => rfl
          | charLit n => rfl
          | link => rfl
          | error c => rfl
          | eof => rfl

theorem frontConsumable_mono {min1 min2 : Nat}
    {rest : List FrontTok} (hle : min1 ≤ min2)
    (h : frontConsumable min2 rest) :
    frontConsumable min1 rest := by
  cases rest with
  | nil => cases h
  | cons t rest =>
      cases t with
      | op o =>
          obtain ⟨hprec, hcase⟩ := h
          refine ⟨hprec, ?_⟩
          cases hcase with
          | inl h => exact Or.inl ⟨h.1, by omega⟩
          | inr h => exact Or.inr ⟨h.1, by omega⟩
      | ident s => cases h
      | keyword s => cases h
      | intLit s sfx => cases h
      | floatLit s sfx => cases h
      | stringLit s => cases h
      | fstringLit s => cases h
      | charLit n => cases h
      | link => cases h
      | error c => cases h
      | eof => cases h

/-- Canonical expressions for the print/parse round trip:
    single-digit integer literals (so the printed text is
    the value), real infix operators, real prefix operators. -/
def ExprCanonical : FrontExpr → Prop
  | FrontExpr.intLit n => n < 10
  | FrontExpr.floatLit _ => True
  | FrontExpr.stringLit _ => True
  | FrontExpr.var _ => True
  | FrontExpr.unary o e =>
      (o = "-" ∨ o = "!" ∨ o = "~") ∧ ExprCanonical e
  | FrontExpr.binary o l r =>
      frontPrec o ≠ 0 ∧ ExprCanonical l ∧ ExprCanonical r

/-- Fully parenthesised token printing of an expression. -/
def exprToks : FrontExpr → List FrontTok
  | FrontExpr.intLit n => [FrontTok.intLit (toString n) ""]
  | FrontExpr.floatLit s => [FrontTok.floatLit s ""]
  | FrontExpr.stringLit s => [FrontTok.stringLit s]
  | FrontExpr.var s => [FrontTok.ident s]
  | FrontExpr.unary o e =>
      FrontTok.op "(" :: FrontTok.op o :: FrontTok.op "(" ::
        exprToks e ++ [FrontTok.op ")", FrontTok.op ")"]
  | FrontExpr.binary o l r =>
      FrontTok.op "(" :: FrontTok.op "(" :: exprToks l ++
        FrontTok.op ")" :: FrontTok.op o :: FrontTok.op "(" ::
        exprToks r ++ [FrontTok.op ")", FrontTok.op ")"]

/-- Fuel bound for parsing a printed expression. -/
def exprFuel : FrontExpr → Nat
  | FrontExpr.intLit _ => 2
  | FrontExpr.floatLit _ => 2
  | FrontExpr.stringLit _ => 2
  | FrontExpr.var _ => 2
  | FrontExpr.unary _ e => exprFuel e + 8
  | FrontExpr.binary _ l r => exprFuel l + exprFuel r + 12

theorem parseExprF_paren {fuel minPrec : Nat}
    {toks rest : List FrontTok} {e : FrontExpr}
    {result : Option (FrontExpr × List FrontTok)}
    (hinner : parseExprF fuel 0 toks =
      some (e, FrontTok.op ")" :: rest))
    (hcont : parseContinueF fuel minPrec e rest = result) :
    parseExprF (fuel + 1) minPrec (FrontTok.op "(" :: toks) =
      result := by
  simp only [parseExprF, hinner, hcont]

theorem parseContinueF_op {fuel minPrec : Nat}
    {o : String} {left rhs : FrontExpr}
    {rest rest' : List FrontTok}
    {result : Option (FrontExpr × List FrontTok)}
    (hprec : frontPrec o ≠ 0)
    (hconsume : (frontRightAssoc o = true ∧
        minPrec ≤ frontPrec o) ∨
      (frontRightAssoc o = false ∧ minPrec < frontPrec o))
    (hrhs : parseExprF fuel
        (if frontRightAssoc o then frontPrec o - 1
         else frontPrec o) rest = some (rhs, rest'))
    (hcont : parseContinueF fuel minPrec
        (FrontExpr.binary o left rhs) rest' = result) :
    parseContinueF (fuel + 1) minPrec left
        (FrontTok.op o :: rest) = result := by
  cases hcase : frontRightAssoc o with
  | true =>
      have hle : minPrec ≤ frontPrec o := by
        cases hconsume with
        | inl h => exact h.2
        | inr h => rw [hcase] at h; cases h.1
      simp only [parseContinueF, if_neg hprec, if_pos hcase,
        if_neg (by omega : ¬frontPrec o < minPrec)]
      rw [if_pos hcase] at hrhs
      rw [hrhs]; exact hcont
  | false =>
      have hlt : minPrec < frontPrec o := by
        cases hconsume with
        | inl h => rw [hcase] at h; cases h.1
        | inr h => exact h.2
      simp only [parseContinueF, if_neg hprec, if_neg (by
        simp [hcase] : ¬frontRightAssoc o = true),
        if_neg (by omega : ¬frontPrec o ≤ minPrec)]
      rw [if_neg (by simp [hcase] :
        ¬frontRightAssoc o = true)] at hrhs
      rw [hrhs]; exact hcont

theorem parseExprF_unary {fuel minPrec : Nat}
    {o : String} {toks rest : List FrontTok} {e : FrontExpr}
    {result : Option (FrontExpr × List FrontTok)}
    (ho : o = "-" ∨ o = "!" ∨ o = "~")
    (hoperand : parseExprF fuel 14 toks = some (e, rest))
    (hcont : parseContinueF fuel minPrec
        (FrontExpr.unary o e) rest = result) :
    parseExprF (fuel + 1) minPrec (FrontTok.op o :: toks) =
      result := by
  rcases ho with rfl | rfl | rfl <;>
    simp only [parseExprF, hoperand, hcont]

/-- Print/parse round trip: a canonical expression printed
    fully parenthesised parses back to itself, consuming
    exactly its printed tokens, at any minimum precedence,
    provided what follows is not an operator the loop would
    consume.  This is the grammar-side invertibility
    property, for the fragment. -/
theorem parseExprF_exprToks :
    ∀ (e : FrontExpr), ExprCanonical e →
      ∀ (fuel minPrec : Nat) (rest : List FrontTok),
        exprFuel e ≤ fuel →
        ¬frontConsumable minPrec rest →
        parseExprF fuel minPrec (exprToks e ++ rest) =
          some (e, rest) := by
  intro e
  induction e with
  | intLit n =>
      intro hcanon fuel minPrec rest hfuel hnot
      have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
          n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
        simp [ExprCanonical] at hcanon; omega
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
        simp [exprFuel] at hfuel; omega⟩
      have hf : 0 < f := by simp [exprFuel] at hfuel; omega
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        simp only [exprToks, List.singleton_append, parseExprF,
          digitsValue] <;>
        exact parseContinueF_eq_of_not_consumable hf hnot
  | floatLit s =>
      intro _ fuel minPrec rest hfuel hnot
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
        simp [exprFuel] at hfuel; omega⟩
      have hf : 0 < f := by simp [exprFuel] at hfuel; omega
      simp only [exprToks, List.singleton_append, parseExprF]
      exact parseContinueF_eq_of_not_consumable hf hnot
  | stringLit s =>
      intro _ fuel minPrec rest hfuel hnot
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
        simp [exprFuel] at hfuel; omega⟩
      have hf : 0 < f := by simp [exprFuel] at hfuel; omega
      simp only [exprToks, List.singleton_append, parseExprF]
      exact parseContinueF_eq_of_not_consumable hf hnot
  | var s =>
      intro _ fuel minPrec rest hfuel hnot
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by
        simp [exprFuel] at hfuel; omega⟩
      have hf : 0 < f := by simp [exprFuel] at hfuel; omega
      simp only [exprToks, List.singleton_append, parseExprF]
      exact parseContinueF_eq_of_not_consumable hf hnot
  | unary o e ih =>
      intro hcanon fuel minPrec rest hfuel hnot
      obtain ⟨ho, hcanon_e⟩ := hcanon
      simp only [exprFuel] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hnot_rparen : ¬frontConsumable 0
          (FrontTok.op ")" :: FrontTok.op ")" :: rest) := by
        simp [frontConsumable, frontPrec]
      have hinner_e : parseExprF (f - 2) 0
            (exprToks e ++
              FrontTok.op ")" :: FrontTok.op ")" :: rest) =
          some (e, FrontTok.op ")" :: FrontTok.op ")" :: rest) :=
        ih hcanon_e (f - 2) 0
          (FrontTok.op ")" :: FrontTok.op ")" :: rest) (by omega) hnot_rparen
      have hoperand : parseExprF (f - 1) 14
            (FrontTok.op "(" :: exprToks e ++
              FrontTok.op ")" :: FrontTok.op ")" :: rest) =
          some (e, FrontTok.op ")" :: rest) := by
        have h := parseExprF_paren (fuel := f - 2)
          (minPrec := 14) (toks := exprToks e ++
            FrontTok.op ")" :: FrontTok.op ")" :: rest)
          (rest := FrontTok.op ")" :: rest) hinner_e
          (parseContinueF_eq_of_not_consumable (by omega)
            (by simp [frontConsumable, frontPrec]))
        have hf2 : f - 2 + 1 = f - 1 := by omega
        rw [hf2] at h
        exact h
      have hunary : parseExprF f 0
            (FrontTok.op o :: FrontTok.op "(" :: exprToks e ++
              FrontTok.op ")" :: FrontTok.op ")" :: rest) =
          some (FrontExpr.unary o e, FrontTok.op ")" :: rest) := by
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        have hoperand' : parseExprF g 14
              (FrontTok.op "(" :: exprToks e ++
                FrontTok.op ")" :: FrontTok.op ")" :: rest) =
            some (e, FrontTok.op ")" :: rest) := by
          have : g + 1 - 1 = g := by omega
          rw [this] at hoperand
          exact hoperand
        exact parseExprF_unary ho hoperand'
          (parseContinueF_eq_of_not_consumable (by omega)
            (by simp [frontConsumable, frontPrec]))
      have h := parseExprF_paren (fuel := f) (minPrec := minPrec)
        (toks := FrontTok.op o :: FrontTok.op "(" :: exprToks e ++
          FrontTok.op ")" :: FrontTok.op ")" :: rest)
        (rest := rest) hunary
        (parseContinueF_eq_of_not_consumable (by omega) hnot)
      simp only [exprToks, List.cons_append, List.append_assoc]
      exact h
  | binary o l r ihl ihr =>
      intro hcanon fuel minPrec rest hfuel hnot
      obtain ⟨hprec, hcanon_l, hcanon_r⟩ := hcanon
      simp only [exprFuel] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hnot_rparen : ∀ mp, ¬frontConsumable mp
          (FrontTok.op ")" :: rest) := by
        intro mp; simp [frontConsumable, frontPrec]
      have hinner_l : parseExprF (f - 1) 0
            (exprToks l ++ (FrontTok.op ")" :: FrontTok.op o ::
              FrontTok.op "(" :: (exprToks r ++
              (FrontTok.op ")" :: FrontTok.op ")" :: rest)))) =
          some (l, FrontTok.op ")" :: FrontTok.op o ::
            FrontTok.op "(" :: (exprToks r ++
            (FrontTok.op ")" :: FrontTok.op ")" :: rest))) :=
        ihl hcanon_l (f - 1) 0
          (FrontTok.op ")" :: FrontTok.op o ::
            FrontTok.op "(" :: (exprToks r ++
            (FrontTok.op ")" :: FrontTok.op ")" :: rest)))
          (by omega)
          (by simp [frontConsumable, frontPrec])
      have hinner_r : parseExprF (f - 3) 0
            (exprToks r ++ (FrontTok.op ")" ::
              FrontTok.op ")" :: rest)) =
          some (r, FrontTok.op ")" :: FrontTok.op ")" :: rest) :=
        ihr hcanon_r (f - 3) 0
          (FrontTok.op ")" :: FrontTok.op ")" :: rest) (by omega)
          (by simp [frontConsumable, frontPrec])
      have hrhs : parseExprF (f - 2)
            (if frontRightAssoc o then frontPrec o - 1
             else frontPrec o)
            (FrontTok.op "(" :: (exprToks r ++
              (FrontTok.op ")" :: FrontTok.op ")" :: rest))) =
          some (r, FrontTok.op ")" :: rest) := by
        have h := parseExprF_paren (fuel := f - 3)
          (minPrec := if frontRightAssoc o then frontPrec o - 1
            else frontPrec o)
          (toks := exprToks r ++ (FrontTok.op ")" ::
            FrontTok.op ")" :: rest))
          (rest := FrontTok.op ")" :: rest) hinner_r
          (parseContinueF_eq_of_not_consumable (by omega)
            (hnot_rparen _))
        have hf3 : f - 3 + 1 = f - 2 := by omega
        rw [hf3] at h
        exact h
      have hcont_op : parseContinueF (f - 1) 0 l
            (FrontTok.op o :: FrontTok.op "(" :: (exprToks r ++
              (FrontTok.op ")" :: FrontTok.op ")" :: rest))) =
          some (FrontExpr.binary o l r,
            FrontTok.op ")" :: rest) := by
        have hconsume : (frontRightAssoc o = true ∧
              0 ≤ frontPrec o) ∨
            (frontRightAssoc o = false ∧ 0 < frontPrec o) := by
          cases hcase : frontRightAssoc o with
          | true => exact Or.inl ⟨rfl, Nat.zero_le _⟩
          | false =>
              exact Or.inr ⟨rfl, Nat.pos_of_ne_zero hprec⟩
        have h := parseContinueF_op (fuel := f - 2)
          (minPrec := 0) (o := o) (left := l) (rhs := r)
          (rest := FrontTok.op "(" :: (exprToks r ++
            (FrontTok.op ")" :: FrontTok.op ")" :: rest)))
          (rest' := FrontTok.op ")" :: rest)
          hprec hconsume hrhs
          (parseContinueF_eq_of_not_consumable (by omega)
            (hnot_rparen 0))
        have hf2 : f - 2 + 1 = f - 1 := by omega
        rw [hf2] at h
        exact h
      have hbinary : parseExprF f 0
            (FrontTok.op "(" :: (exprToks l ++
              (FrontTok.op ")" :: FrontTok.op o ::
              FrontTok.op "(" :: (exprToks r ++
              (FrontTok.op ")" :: FrontTok.op ")" :: rest))))) =
          some (FrontExpr.binary o l r,
            FrontTok.op ")" :: rest) := by
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        have hinner_l' : parseExprF g 0
              (exprToks l ++ (FrontTok.op ")" :: FrontTok.op o ::
                FrontTok.op "(" :: (exprToks r ++
                (FrontTok.op ")" :: FrontTok.op ")" :: rest)))) =
            some (l, FrontTok.op ")" :: FrontTok.op o ::
              FrontTok.op "(" :: (exprToks r ++
              (FrontTok.op ")" :: FrontTok.op ")" :: rest))) := by
          have : g + 1 - 1 = g := by omega
          rw [this] at hinner_l
          exact hinner_l
        have hcont_op' : parseContinueF g 0 l
              (FrontTok.op o :: FrontTok.op "(" :: (exprToks r ++
                (FrontTok.op ")" :: FrontTok.op ")" :: rest))) =
            some (FrontExpr.binary o l r,
              FrontTok.op ")" :: rest) := by
          have : g + 1 - 1 = g := by omega
          rw [this] at hcont_op
          exact hcont_op
        simp only [parseExprF, hinner_l']
        exact hcont_op'
      have h := parseExprF_paren (fuel := f) (minPrec := minPrec)
        (toks := FrontTok.op "(" :: (exprToks l ++
          (FrontTok.op ")" :: FrontTok.op o ::
          FrontTok.op "(" :: (exprToks r ++
          (FrontTok.op ")" :: FrontTok.op ")" :: rest)))))
        (rest := rest) hbinary
        (parseContinueF_eq_of_not_consumable (by omega) hnot)
      simp only [exprToks, List.cons_append, List.append_assoc,
        List.nil_append, List.singleton_append]
      exact h

/-- Drop one optional semicolon: semicolons are optional in
    XPhage, and the real parser matches them optionally after
    statements. -/
def dropSemi : List FrontTok → List FrontTok
  | FrontTok.op ";" :: rest => rest
  | toks => toks

/-- Tokens that can start an expression in the fragment. -/
def canStartExpr : List FrontTok → Bool
  | FrontTok.intLit _ _ :: _ => true
  | FrontTok.floatLit _ _ :: _ => true
  | FrontTok.stringLit _ :: _ => true
  | FrontTok.ident _ :: _ => true
  | FrontTok.op "-" :: _ => true
  | FrontTok.op "!" :: _ => true
  | FrontTok.op "~" :: _ => true
  | FrontTok.op "(" :: _ => true
  | _ => false

/- Statement/block parser for the fragment: `shadow` with an
   optional initializer, `return` with an optional value,
   `beam`, `if`/`else`, `while`, and expression statements,
   with optional semicolons.  Fuel-bounded. -/
mutual
def parseStmtF : Nat → List FrontTok →
    Option (FrontStmt × List FrontTok)
  | 0, _ => none
  | fuel + 1, FrontTok.keyword "shadow" ::
      FrontTok.ident name :: rest =>
      match rest with
      | FrontTok.op "=" :: rest' =>
          match parseExprF fuel 0 rest' with
          | some (e, rest'') =>
              some (FrontStmt.shadow name (some e),
                dropSemi rest'')
          | none => none
      | _ => some (FrontStmt.shadow name none, dropSemi rest)
  | fuel + 1, FrontTok.keyword "return" :: rest =>
      if canStartExpr rest then
        match parseExprF fuel 0 rest with
        | some (e, rest') =>
            some (FrontStmt.returnStmt (some e), dropSemi rest')
        | none => none
      else some (FrontStmt.returnStmt none, dropSemi rest)
  | fuel + 1, FrontTok.keyword "beam" :: rest =>
      match parseExprF fuel 0 rest with
      | some (e, rest') =>
          some (FrontStmt.beam e, dropSemi rest')
      | none => none
  | fuel + 1, FrontTok.keyword "if" :: rest =>
      match parseExprF fuel 0 rest with
      | some (cond, rest') =>
          match parseBlockF fuel rest' with
          | some (thenBody, FrontTok.keyword "else" :: rest'') =>
              match parseBlockF fuel rest'' with
              | some (elseBody, rest''') =>
                  some (FrontStmt.ifStmt cond thenBody elseBody,
                    rest''')
              | none => none
          | some (thenBody, rest'') =>
              some (FrontStmt.ifStmt cond thenBody [], rest'')
          | none => none
      | none => none
  | fuel + 1, FrontTok.keyword "while" :: rest =>
      match parseExprF fuel 0 rest with
      | some (cond, rest') =>
          match parseBlockF fuel rest' with
          | some (body, rest'') =>
              some (FrontStmt.whileStmt cond body, rest'')
          | none => none
      | none => none
  | fuel + 1, toks =>
      match parseExprF fuel 0 toks with
      | some (e, rest) =>
          some (FrontStmt.exprStmt e, dropSemi rest)
      | none => none

def parseStmtsF : Nat → List FrontTok →
    Option (List FrontStmt × List FrontTok)
  | 0, _ => none
  | _fuel + 1, [] => some ([], [])
  | _fuel + 1, FrontTok.op "}" :: rest =>
      some ([], FrontTok.op "}" :: rest)
  | _fuel + 1, FrontTok.eof :: rest =>
      some ([], FrontTok.eof :: rest)
  | fuel + 1, toks =>
      match parseStmtF fuel toks with
      | some (stmt, rest) =>
          match parseStmtsF fuel rest with
          | some (stmts, rest') => some (stmt :: stmts, rest')
          | none => none
      | none => none

def parseBlockF : Nat → List FrontTok →
    Option (List FrontStmt × List FrontTok)
  | 0, _ => none
  | fuel + 1, FrontTok.op "{" :: rest =>
      match parseStmtsF fuel rest with
      | some (stmts, FrontTok.op "}" :: rest') =>
          some (stmts, rest')
      | _ => none
  | _fuel + 1, _ => none
end

/-- A type name token: an identifier or a type keyword. -/
def parseTyName : List FrontTok → Option (String × List FrontTok)
  | FrontTok.ident s :: rest => some (s, rest)
  | FrontTok.keyword s :: rest => some (s, rest)
  | _ => none

/-- An optional mode qualifier before a type: `own`, `ref`,
    or `mut_ref`; absence is plain value semantics. -/
def parseModeTy (toks : List FrontTok) :
    Option (String × String × List FrontTok) :=
  match toks with
  | FrontTok.keyword "own" :: rest =>
      match parseTyName rest with
      | some (ty, rest') => some ("own", ty, rest')
      | none => none
  | FrontTok.keyword "ref" :: rest =>
      match parseTyName rest with
      | some (ty, rest') => some ("ref", ty, rest')
      | none => none
  | FrontTok.keyword "mut_ref" :: rest =>
      match parseTyName rest with
      | some (ty, rest') => some ("mut_ref", ty, rest')
      | none => none
  | _ =>
      match parseTyName toks with
      | some (ty, rest') => some ("", ty, rest')
      | none => none

/-- Parameter list up to the closing parenthesis. -/
def parseParamsF : Nat → List FrontTok →
    Option (List FrontParam × List FrontTok)
  | 0, _ => none
  | _fuel + 1, FrontTok.op ")" :: rest => some ([], rest)
  | fuel + 1, FrontTok.ident name :: FrontTok.op ":" :: rest =>
      match parseModeTy rest with
      | some (mode, ty, FrontTok.op "," :: rest') =>
          match parseParamsF fuel rest' with
          | some (params, rest'') =>
              some (⟨name, mode, ty⟩ :: params, rest'')
          | none => none
      | some (mode, ty, FrontTok.op ")" :: rest') =>
          some ([⟨name, mode, ty⟩], rest')
      | _ => none
  | _fuel + 1, _ => none

/-- One `pulse` declaration: name, parameters, optional
    `-> mode type` return, and a block body. -/
def parseDeclF : Nat → List FrontTok →
    Option (FrontDecl × List FrontTok)
  | 0, _ => none
  | fuel + 1, FrontTok.keyword "pulse" ::
      FrontTok.ident name :: FrontTok.op "(" :: rest =>
      match parseParamsF fuel rest with
      | some (params, FrontTok.op "->" :: rest') =>
          match parseModeTy rest' with
          | some (retMode, retTy, rest'') =>
              match parseBlockF fuel rest'' with
              | some (body, rest''') =>
                  some (⟨name, params, retMode, retTy, body⟩,
                    rest''')
              | none => none
          | none => none
      | some (params, rest') =>
          match parseBlockF fuel rest' with
          | some (body, rest'') =>
              some (⟨name, params, "", "void", body⟩, rest'')
          | none => none
      | none => none
  | _fuel + 1, _ => none

/-- A program of `pulse` declarations up to the EOF
    sentinel. -/
def parseDeclsF : Nat → List FrontTok →
    Option (List FrontDecl × List FrontTok)
  | 0, _ => none
  | _fuel + 1, [] => some ([], [])
  | _fuel + 1, FrontTok.eof :: rest =>
      some ([], FrontTok.eof :: rest)
  | fuel + 1, toks =>
      match parseDeclF fuel toks with
      | some (decl, rest) =>
          match parseDeclsF fuel rest with
          | some (decls, rest') => some (decl :: decls, rest')
          | none => none
      | none => none

/-- Lex then parse a whole program: the front-end pipeline
    for the fragment. -/
def parseProgramSource (s : String) : Option (List FrontDecl) :=
  let toks := lexSource s
  match parseDeclsF (toks.length * 8 + 64) toks with
  | some (decls, [FrontTok.eof]) => some decls
  | some (decls, []) => some decls
  | _ => none

/-- A whole pulse through lexing and parsing, with the
    precedence of `1 + 2 * 3` resolved inside. -/
example : parseProgramSource
    "pulse main() -> int { shadow x = 1 + 2 * 3 return x }" =
    some [⟨"main", [], "", "int",
      [FrontStmt.shadow "x" (some (FrontExpr.binary "+"
          (FrontExpr.intLit 1)
          (FrontExpr.binary "*" (FrontExpr.intLit 2)
            (FrontExpr.intLit 3)))),
       FrontStmt.returnStmt (some (FrontExpr.var "x"))]⟩] := rfl

/-- Semicolons are optional: the same program with and
    without them parses to the same declarations. -/
example : parseProgramSource
    "pulse main() -> int { shadow x = 1; return x; }" =
    parseProgramSource
    "pulse main() -> int { shadow x = 1 return x }" := rfl

/-- Mode-qualified parameters and a borrow return:
    `mut_ref` in, plain value in, `ref` out. -/
example : parseProgramSource
    "pulse append(values: mut_ref Vec, value: int) -> ref Vec { return values }" =
    some [⟨"append",
      [⟨"values", "mut_ref", "Vec"⟩, ⟨"value", "", "int"⟩],
      "ref", "Vec",
      [FrontStmt.returnStmt (some (FrontExpr.var "values"))]⟩] :=
  rfl

/-- Control flow and `beam` in the fragment. -/
example : parseProgramSource
    "pulse main() -> int { shadow x = 0 while x < 3 { x = x + 1 } if x == 3 { beam x } else { beam 0 } return x }" =
    some [⟨"main", [], "", "int",
      [FrontStmt.shadow "x" (some (FrontExpr.intLit 0)),
       FrontStmt.whileStmt
         (FrontExpr.binary "<" (FrontExpr.var "x")
           (FrontExpr.intLit 3))
         [FrontStmt.exprStmt (FrontExpr.binary "="
           (FrontExpr.var "x")
           (FrontExpr.binary "+" (FrontExpr.var "x")
             (FrontExpr.intLit 1)))],
       FrontStmt.ifStmt
         (FrontExpr.binary "==" (FrontExpr.var "x")
           (FrontExpr.intLit 3))
         [FrontStmt.beam (FrontExpr.var "x")]
         [FrontStmt.beam (FrontExpr.intLit 0)],
       FrontStmt.returnStmt (some (FrontExpr.var "x"))]⟩] := rfl

/-- Determinism of the whole front-end pipeline on the
    fragment: parsing is a function of the source text. -/
theorem parseProgramSource_deterministic {s : String}
    {d1 d2 : Option (List FrontDecl)}
    (h1 : parseProgramSource s = d1)
    (h2 : parseProgramSource s = d2) : d1 = d2 :=
  h1.symm.trans h2



/- ── Ownership sema core: qualifier flow, stored borrows,
   and aliasing-XOR-mutability ──

   Research grounding (ideas in XPhage's own form, no code
   copied): Jung, Jourdan, Krebbers & Dreyer, "RustBelt",
   POPL 2018 — ownership as a uniquely held capability:
   a mutable reference is exclusive, shared references are
   read-only and duplicable, and ownership transfer makes
   the source unusable.  Weiss, Gierczak, Patterson,
   Matsakis & Ahmed, "Oxide: The Essence of Rust",
   arXiv:1903.00982 — a source-level borrow checker whose
   accepted programs maintain exactly that discipline.
   The rules below mirror the real semantic analyser
   (compiler/xphage_sema): the qualifier lattice
   `own`/`mut_ref`/`ref`/plain value with downgrades to
   `ref`, `ref` to `mut_ref` as XP3003 and
   `ref`/`mut_ref` to `own` as XP3006
   (`check_qualifier_flow`), borrow-return provenance
   XP3005 (`ref_origin_of`: a returned borrow must alias
   a `ref`/`mut_ref` parameter, not a local or a copy),
   borrowed-storage-into-`own` XP3006
   (`borrowed_origin_of`), and stored borrows XP3007
   (`validate_type_string`: a top-level `ref`/`mut_ref`
   is a passing/binding qualifier at a boundary, while
   stored positions — forge field, enum payload, generic
   argument, tuple element — reject it, and a closure
   type re-opens the boundary for its own parameter and
   return).  This sits beside the earlier ownership
   checker core (XP3001/XP3002/XP3004), partial-move and
   XP3008 invalidation cores; it does not repeat them.

   Coverage, honestly: qualifier flow between the four
   qualifiers, stored-borrow checking over a type-shape
   fragment, and a statement-level mode-flow checker over
   bindings with live/moved state, parameter provenance
   and live shared/mutable borrows, proving that accepted
   programs maintain aliasing-XOR-mutability and that
   each rejected shape is rejected for its stated code.
   Not modelled: place paths and partial moves (the
   earlier core), borrow invalidation and loan liveness
   (XP3008/XP3020 cores), capsule escape XP3009, region
   inference, generics, closures capturing borrows, and
   the rest of semantic analysis (types, names, calls).
   Nothing here shows the C++ analyser emits this shape;
   this is a mechanised model of the stated fragment,
   not a whole-language or Rust-level claim, and the
   limitations section stays. -/

/-- Ownership qualifier of a binding or sink.  Plain is
    value semantics: the default, no annotation. -/
inductive Qual where
  | plain | own | ref | mutRef
  deriving DecidableEq, Repr

/-- Qualifier flow: may a value with qualifier `have` flow
    into a sink declared `want`?  `own`/`mut_ref` downgrade
    to `ref`; a plain sink copies from anything; a `ref`
    sink borrows anything; a `mut_ref` sink needs mutable
    or owned storage, never a shared `ref`; an `own` sink
    needs owned or plain storage, never borrowed storage. -/
def flowOk : Qual → Qual → Bool
  | .plain, _ => true
  | .ref, _ => true
  | .mutRef, .ref => false
  | .mutRef, _ => true
  | .own, .ref => false
  | .own, .mutRef => false
  | .own, _ => true

/-- The diagnostic for a rejected flow: XP3003 for
    `ref` upgraded to `mut_ref`, XP3006 for borrowed
    storage moved into `own`. -/
def flowDiag : Qual → Qual → Option Nat
  | .mutRef, .ref => some 3003
  | .own, .ref => some 3006
  | .own, .mutRef => some 3006
  | _, _ => none

theorem flowOk_false_iff_diag (want src : Qual) :
    flowOk want src = false ↔ flowDiag want src ≠ none := by
  cases want <;> cases src <;> simp [flowOk, flowDiag]

theorem flowOk_ref_downgrade (src : Qual) :
    flowOk .ref src = true := by cases src <;> rfl

theorem flowOk_plain_copy (src : Qual) :
    flowOk .plain src = true := by cases src <;> rfl

theorem flowDiag_mutRef_ref :
    flowDiag .mutRef .ref = some 3003 := rfl

theorem flowDiag_own_borrowed :
    flowDiag .own .ref = some 3006 ∧
    flowDiag .own .mutRef = some 3006 := ⟨rfl, rfl⟩

/-- Type shapes for the stored-borrow check.  `field`,
    `payload`, `genericArg` and `tupleElem` are the stored
    positions of the real checker; `closure` re-opens the
    boundary for its parameter and return shapes. -/
inductive OwnTy where
  | scalar
  | pair (a b : OwnTy)
  | vecOf (t : OwnTy)
  | mapOf (k v : OwnTy)
  | ownOf (t : OwnTy)
  | refOf (t : OwnTy)
  | mutRefOf (t : OwnTy)
  | field (t : OwnTy)
  | payload (t : OwnTy)
  | genericArg (t : OwnTy)
  | tupleElem (t : OwnTy)
  | closure (param ret : OwnTy)
  deriving DecidableEq, Repr

/- No borrow in a stored position, as a judgement. -/
mutual
inductive NoStoredBorrow : OwnTy → Prop where
  | scalar : NoStoredBorrow .scalar
  | pair {a b} : NoStoredBorrow a → NoStoredBorrow b →
      NoStoredBorrow (.pair a b)
  | vecOf {t} : NoStoredBorrow t → NoStoredBorrow (.vecOf t)
  | mapOf {k v} : NoStoredBorrow k → NoStoredBorrow v →
      NoStoredBorrow (.mapOf k v)
  | ownOf {t} : NoStoredBorrow t → NoStoredBorrow (.ownOf t)
  | field {t} : NoStoredBorrow t → NoStoredBorrow (.field t)
  | payload {t} : NoStoredBorrow t →
      NoStoredBorrow (.payload t)
  | genericArg {t} : NoStoredBorrow t →
      NoStoredBorrow (.genericArg t)
  | tupleElem {t} : NoStoredBorrow t →
      NoStoredBorrow (.tupleElem t)
  | closure {p r} : BoundaryOkProp p → BoundaryOkProp r →
      NoStoredBorrow (.closure p r)

inductive BoundaryOkProp : OwnTy → Prop where
  | refOf {t} : NoStoredBorrow t →
      BoundaryOkProp (.refOf t)
  | mutRefOf {t} : NoStoredBorrow t →
      BoundaryOkProp (.mutRefOf t)
  | stored {t} : NoStoredBorrow t → BoundaryOkProp t
end

/- The executable stored-borrow check (XP3007), mirroring
    `validate_type_string` with `borrow_boundary = false`,
    and the boundary check: a top-level `ref`/`mut_ref`
    qualifier is allowed, its contents are stored. -/
mutual
def storedOk : OwnTy → Bool
  | .scalar => true
  | .pair a b => storedOk a && storedOk b
  | .vecOf t => storedOk t
  | .mapOf k v => storedOk k && storedOk v
  | .ownOf t => storedOk t
  | .refOf _ => false
  | .mutRefOf _ => false
  | .field t => storedOk t
  | .payload t => storedOk t
  | .genericArg t => storedOk t
  | .tupleElem t => storedOk t
  | .closure p r => boundaryOk p && boundaryOk r

def boundaryOk : OwnTy → Bool
  | .refOf t => storedOk t
  | .mutRefOf t => storedOk t
  | t => storedOk t
end

/-- Soundness and completeness of the stored-borrow check
    against the judgement, in both positions. -/
theorem storedOk_iff :
    ∀ t : OwnTy,
      (storedOk t = true ↔ NoStoredBorrow t) ∧
      (boundaryOk t = true ↔ BoundaryOkProp t) := by
  intro t
  induction t with
  | scalar =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro _; exact .scalar
        · intro _; trivial
      · constructor
        · intro _; exact .stored .scalar
        · intro _; trivial
  | pair a b iha ihb =>
      refine ⟨?_, ?_⟩ <;>
        simp only [storedOk, boundaryOk, Bool.and_eq_true]
      · constructor
        · rintro ⟨ha, hb⟩
          exact .pair (iha.1.mp ha) (ihb.1.mp hb)
        · intro h
          cases h with
          | pair ha hb => exact ⟨iha.1.mpr ha, ihb.1.mpr hb⟩
      · constructor
        · rintro ⟨ha, hb⟩
          exact .stored (.pair (iha.1.mp ha) (ihb.1.mp hb))
        · intro h
          cases h with
          | stored h =>
              cases h with
              | pair ha hb => exact ⟨iha.1.mpr ha, ihb.1.mpr hb⟩
  | vecOf t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; exact .vecOf (ih.1.mp h)
        · intro h; cases h with | vecOf h => exact ih.1.mpr h
      · constructor
        · intro h; exact .stored (.vecOf (ih.1.mp h))
        · intro h
          cases h with
          | stored h =>
              cases h with | vecOf h => exact ih.1.mpr h
  | mapOf k v ihk ihv =>
      refine ⟨?_, ?_⟩ <;>
        simp only [storedOk, boundaryOk, Bool.and_eq_true]
      · constructor
        · rintro ⟨hk, hv⟩
          exact .mapOf (ihk.1.mp hk) (ihv.1.mp hv)
        · intro h
          cases h with
          | mapOf hk hv => exact ⟨ihk.1.mpr hk, ihv.1.mpr hv⟩
      · constructor
        · rintro ⟨hk, hv⟩
          exact .stored (.mapOf (ihk.1.mp hk) (ihv.1.mp hv))
        · intro h
          cases h with
          | stored h =>
              cases h with
              | mapOf hk hv =>
                  exact ⟨ihk.1.mpr hk, ihv.1.mpr hv⟩
  | ownOf t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; exact .ownOf (ih.1.mp h)
        · intro h; cases h with | ownOf h => exact ih.1.mpr h
      · constructor
        · intro h; exact .stored (.ownOf (ih.1.mp h))
        · intro h
          cases h with
          | stored h =>
              cases h with | ownOf h => exact ih.1.mpr h
  | refOf t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; cases h
        · intro h; cases h
      · constructor
        · intro h; exact .refOf (ih.1.mp h)
        · intro h
          cases h with
          | refOf h => exact ih.1.mpr h
          | stored h => cases h
  | mutRefOf t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; cases h
        · intro h; cases h
      · constructor
        · intro h; exact .mutRefOf (ih.1.mp h)
        · intro h
          cases h with
          | mutRefOf h => exact ih.1.mpr h
          | stored h => cases h
  | field t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; exact .field (ih.1.mp h)
        · intro h; cases h with | field h => exact ih.1.mpr h
      · constructor
        · intro h; exact .stored (.field (ih.1.mp h))
        · intro h
          cases h with
          | stored h =>
              cases h with | field h => exact ih.1.mpr h
  | payload t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; exact .payload (ih.1.mp h)
        · intro h
          cases h with | payload h => exact ih.1.mpr h
      · constructor
        · intro h; exact .stored (.payload (ih.1.mp h))
        · intro h
          cases h with
          | stored h =>
              cases h with | payload h => exact ih.1.mpr h
  | genericArg t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; exact .genericArg (ih.1.mp h)
        · intro h
          cases h with | genericArg h => exact ih.1.mpr h
      · constructor
        · intro h; exact .stored (.genericArg (ih.1.mp h))
        · intro h
          cases h with
          | stored h =>
              cases h with | genericArg h => exact ih.1.mpr h
  | tupleElem t ih =>
      refine ⟨?_, ?_⟩ <;> simp only [storedOk, boundaryOk]
      · constructor
        · intro h; exact .tupleElem (ih.1.mp h)
        · intro h
          cases h with | tupleElem h => exact ih.1.mpr h
      · constructor
        · intro h; exact .stored (.tupleElem (ih.1.mp h))
        · intro h
          cases h with
          | stored h =>
              cases h with | tupleElem h => exact ih.1.mpr h
  | closure p r ihp ihr =>
      refine ⟨?_, ?_⟩ <;>
        simp only [storedOk, boundaryOk, Bool.and_eq_true]
      · constructor
        · rintro ⟨hp, hr⟩
          exact .closure (ihp.2.mp hp) (ihr.2.mp hr)
        · intro h
          cases h with
          | closure hp hr =>
              exact ⟨ihp.2.mpr hp, ihr.2.mpr hr⟩
      · constructor
        · rintro ⟨hp, hr⟩
          exact .stored (.closure (ihp.2.mp hp) (ihr.2.mp hr))
        · intro h
          cases h with
          | stored h =>
              cases h with
              | closure hp hr =>
                  exact ⟨ihp.2.mpr hp, ihr.2.mpr hr⟩

/-- XP3007 shapes: a borrow in a stored position is
    rejected, the same borrow at a boundary is accepted,
    and a closure type re-opens the boundary. -/
example : storedOk (.field (.refOf .scalar)) = false := by
  simp [storedOk]
example : boundaryOk (.refOf .scalar) = true := by
  simp [boundaryOk, storedOk]
example : storedOk (.closure (.refOf .scalar)
    (.mutRefOf .scalar)) = true := by
  simp [storedOk, boundaryOk]
example : boundaryOk (.refOf (.field (.refOf .scalar))) =
    false := by simp [boundaryOk, storedOk]
example : storedOk (.vecOf (.genericArg (.mutRefOf .scalar))) =
    false := by simp [storedOk]


/-- One binding in the mode-flow checker: qualifier,
    live/moved state, whether it is a parameter, and the
    origin it borrows from (`none`: storage owned here). -/
structure SemaBinding where
  qual : Qual
  live : Bool
  isParam : Bool
  origin : Option Nat
  deriving DecidableEq, Repr

/-- Checker state: bindings by id (newest first, so a
    moved/reinitialised binding shadows its earlier self)
    and live borrows as (origin id, is-mutable) pairs. -/
structure SemaState where
  bindings : List (Nat × SemaBinding)
  borrows : List (Nat × Bool)
  deriving DecidableEq, Repr

def semaLookup (st : SemaState) (id : Nat) : Option SemaBinding :=
  st.bindings.lookup id

/-- The storage a binding ultimately borrows: its origin
    when it is itself a borrow, otherwise itself. -/
def semaOrigin (id : Nat) (b : SemaBinding) : Nat :=
  b.origin.getD id

def anyBorrowOf (origin : Nat) (borrows : List (Nat × Bool)) :
    Bool :=
  borrows.any (fun b => b.1 == origin)

def anyMutBorrowOf (origin : Nat)
    (borrows : List (Nat × Bool)) : Bool :=
  borrows.any (fun b => b.1 == origin && b.2)

/-- Statement-level ownership operations. -/
inductive SemaOp where
  | declare (id : Nat) (qual : Qual) (isParam : Bool)
      (origin : Option Nat)
  | read (id : Nat)
  | copyPlain (id : Nat)
  | write (id : Nat)
  | moveOwn (id : Nat)
  | borrowShared (id : Nat)
  | borrowMut (id : Nat)
  | endBorrow (origin : Nat) (mutable : Bool)
  | returnBorrow (id : Nat)
  | storeBorrow (ty : OwnTy)
  | reinit (id : Nat)
  deriving DecidableEq, Repr

/-- One checker step; `none` is rejection.  Value
    semantics by default: `copyPlain` and `read` leave the
    source live, only `moveOwn` moves.  Writing through
    a `ref` is XP3003, moving borrowed storage into `own`
    is XP3006, returning a borrow of a local is XP3005,
    storing a borrow is XP3007, and a mutable borrow
    needs no live borrow of its origin while a shared
    borrow needs no live mutable borrow. -/
def semaStep (st : SemaState) : SemaOp → Option SemaState
  | .declare id qual isParam origin =>
      if semaLookup st id = none then
        some { st with
          bindings :=
            (id, ⟨qual, true, isParam, origin⟩) :: st.bindings }
      else none
  | .read id =>
      match semaLookup st id with
      | some b => if b.live then some st else none
      | none => none
  | .copyPlain id =>
      match semaLookup st id with
      | some b => if b.live then some st else none
      | none => none
  | .write id =>
      match semaLookup st id with
      | some b =>
          if b.live && b.qual != .ref &&
              !(anyBorrowOf id st.borrows) then
            some st
          else none
      | none => none
  | .moveOwn id =>
      match semaLookup st id with
      | some b =>
          if b.live && flowOk .own b.qual &&
              b.origin = none &&
              !(anyBorrowOf id st.borrows) then
            some { st with
              bindings :=
                (id, { b with live := false }) :: st.bindings }
          else none
      | none => none
  | .borrowShared id =>
      match semaLookup st id with
      | some b =>
          if b.live &&
              !(anyMutBorrowOf (semaOrigin id b) st.borrows) then
            some { st with
              borrows := (semaOrigin id b, false) :: st.borrows }
          else none
      | none => none
  | .borrowMut id =>
      match semaLookup st id with
      | some b =>
          if b.live && flowOk .mutRef b.qual &&
              !(anyBorrowOf (semaOrigin id b) st.borrows) then
            some { st with
              borrows := (semaOrigin id b, true) :: st.borrows }
          else none
      | none => none
  | .endBorrow origin mutable =>
      if (origin, mutable) ∈ st.borrows then
        some { st with
          borrows := st.borrows.erase (origin, mutable) }
      else none
  | .returnBorrow id =>
      match semaLookup st id with
      | some b =>
          if b.live && b.isParam &&
              (b.qual == .ref || b.qual == .mutRef) then
            some st
          else none
      | none => none
  | .storeBorrow ty =>
      if storedOk ty then some st else none
  | .reinit id =>
      match semaLookup st id with
      | some b =>
          if !(anyBorrowOf id st.borrows) then
            some { st with
              bindings :=
                (id, { b with live := true }) :: st.bindings }
          else none
      | none => none

/-- Aliasing XOR mutability: two distinct live borrows of
    one origin are both shared.  Equivalently there is
    never a mutable borrow alongside any other borrow of
    the same storage. -/
def NoMutAlias (borrows : List (Nat × Bool)) : Prop :=
  ∀ b₁ ∈ borrows, ∀ b₂ ∈ borrows, b₁.1 = b₂.1 →
    b₁ = b₂ ∨ (b₁.2 = false ∧ b₂.2 = false)

theorem anyBorrowOf_false {origin : Nat}
    {borrows : List (Nat × Bool)}
    (h : anyBorrowOf origin borrows = false) :
    ∀ b ∈ borrows, b.1 ≠ origin := by
  intro b hb hEq
  have : (fun x : Nat × Bool => x.1 == origin) b = true := by
    simp [hEq]
  have := List.any_eq_true.mpr (⟨b, hb, this⟩ :
    ∃ x ∈ borrows, (fun y : Nat × Bool => y.1 == origin) x = true)
  rw [anyBorrowOf] at h
  rw [this] at h
  cases h

theorem anyMutBorrowOf_false {origin : Nat}
    {borrows : List (Nat × Bool)}
    (h : anyMutBorrowOf origin borrows = false) :
    ∀ b ∈ borrows, b.1 = origin → b.2 = false := by
  intro b hb hEq
  cases hb2 : b.2 with
  | false => rfl
  | true =>
      have htrue :
          (fun x : Nat × Bool => x.1 == origin && x.2) b =
            true := by simp [hEq, hb2]
      have := List.any_eq_true.mpr (⟨b, hb, htrue⟩ :
    ∃ x ∈ borrows,
      (fun y : Nat × Bool => y.1 == origin && y.2) x = true)
      rw [anyMutBorrowOf] at h
      rw [this] at h
      cases h

theorem NoMutAlias_cons_shared {origin : Nat}
    {borrows : List (Nat × Bool)}
    (hInv : NoMutAlias borrows)
    (hNoMut : anyMutBorrowOf origin borrows = false) :
    NoMutAlias ((origin, false) :: borrows) := by
  intro b₁ hb₁ b₂ hb₂ hSame
  cases hb₁ with
  | head =>
      cases hb₂ with
      | head => exact Or.inl rfl
      | tail _ hb₂ =>
          refine Or.inr ⟨rfl, ?_⟩
          exact anyMutBorrowOf_false hNoMut b₂ hb₂ hSame.symm
  | tail _ hb₁ =>
      cases hb₂ with
      | head =>
          refine Or.inr ⟨?_, rfl⟩
          exact anyMutBorrowOf_false hNoMut b₁ hb₁ hSame
      | tail _ hb₂ => exact hInv b₁ hb₁ b₂ hb₂ hSame

theorem NoMutAlias_cons_mut {origin : Nat}
    {borrows : List (Nat × Bool)}
    (hInv : NoMutAlias borrows)
    (hNone : anyBorrowOf origin borrows = false) :
    NoMutAlias ((origin, true) :: borrows) := by
  intro b₁ hb₁ b₂ hb₂ hSame
  cases hb₁ with
  | head =>
      cases hb₂ with
      | head => exact Or.inl rfl
      | tail _ hb₂ =>
          exact absurd hSame.symm
            (anyBorrowOf_false hNone b₂ hb₂)
  | tail _ hb₁ =>
      cases hb₂ with
      | head =>
          exact absurd hSame
            (anyBorrowOf_false hNone b₁ hb₁)
      | tail _ hb₂ => exact hInv b₁ hb₁ b₂ hb₂ hSame

theorem NoMutAlias_erase {borrows : List (Nat × Bool)}
    {b : Nat × Bool} (hInv : NoMutAlias borrows) :
    NoMutAlias (borrows.erase b) := by
  intro b₁ hb₁ b₂ hb₂ hSame
  exact hInv b₁ (List.mem_of_mem_erase hb₁) b₂
    (List.mem_of_mem_erase hb₂) hSame

/-- Every accepted step preserves aliasing XOR
    mutability. -/
theorem ownStep_preserves {st st' : SemaState} {op : SemaOp}
    (hInv : NoMutAlias st.borrows)
    (hStep : semaStep st op = some st') :
    NoMutAlias st'.borrows := by
  cases op with
  | declare id qual isParam origin =>
      simp only [semaStep] at hStep
      split at hStep
      · injection hStep with hStep
        rw [← hStep]; exact hInv
      · cases hStep
  | read id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · injection hStep with hStep
            rw [← hStep]; exact hInv
          · cases hStep
  | copyPlain id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · injection hStep with hStep
            rw [← hStep]; exact hInv
          · cases hStep
  | write id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · injection hStep with hStep
            rw [← hStep]; exact hInv
          · cases hStep
  | moveOwn id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · injection hStep with hStep
            rw [← hStep]; exact hInv
          · cases hStep
  | borrowShared id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · rename_i hCond
            injection hStep with hStep
            rw [← hStep]
            apply NoMutAlias_cons_shared hInv
            simp only [Bool.and_eq_true, Bool.not_eq_true] at hCond
            exact by simpa using hCond.2
          · cases hStep
  | borrowMut id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · rename_i hCond
            injection hStep with hStep
            rw [← hStep]
            apply NoMutAlias_cons_mut hInv
            simp only [Bool.and_eq_true, Bool.not_eq_true] at hCond
            exact by simpa using hCond.2
          · cases hStep
  | endBorrow origin mutable =>
      simp only [semaStep] at hStep
      split at hStep
      · injection hStep with hStep
        rw [← hStep]
        exact NoMutAlias_erase hInv
      · cases hStep
  | returnBorrow id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · injection hStep with hStep
            rw [← hStep]; exact hInv
          · cases hStep
  | storeBorrow ty =>
      simp only [semaStep] at hStep
      split at hStep
      · injection hStep with hStep
        rw [← hStep]; exact hInv
      · cases hStep
  | reinit id =>
      simp only [semaStep] at hStep
      cases hLook : semaLookup st id with
      | none => simp only [hLook] at hStep; cases hStep
      | some b =>
          simp only [hLook] at hStep
          split at hStep
          · injection hStep with hStep
            rw [← hStep]; exact hInv
          · cases hStep

/-- Run a whole modelled program. -/
def semaRun : List SemaOp → SemaState → Option SemaState
  | [], st => some st
  | op :: ops, st =>
      match semaStep st op with
      | some st' => semaRun ops st'
      | none => none

/-- An accepted program maintains aliasing XOR mutability
    from an invariant initial state: no simultaneous
    mutable alias is ever accepted. -/
theorem ownRun_preserves :
    ∀ (ops : List SemaOp) {st st' : SemaState},
      NoMutAlias st.borrows → semaRun ops st = some st' →
      NoMutAlias st'.borrows := by
  intro ops
  induction ops with
  | nil =>
      intro st st' hInv hRun
      simp only [semaRun] at hRun
      injection hRun with hRun
      rw [← hRun]; exact hInv
  | cons op ops ih =>
      intro st st' hInv hRun
      simp only [semaRun] at hRun
      cases hStep : semaStep st op with
      | none => rw [hStep] at hRun; cases hRun
      | some st'' =>
          rw [hStep] at hRun
          exact ih (ownStep_preserves hInv hStep) hRun

/-- Every prefix of an accepted program also maintains
    the invariant. -/
theorem ownRun_prefix_preserves {ops pre : List SemaOp}
    {st stMid st' : SemaState}
    (hInv : NoMutAlias st.borrows)
    (hPre : semaRun pre st = some stMid)
    (hAll : semaRun (pre ++ ops) st = some st') :
    NoMutAlias stMid.borrows :=
  ownRun_preserves pre hInv hPre

/-- Accepted write is never through a `ref` (XP3003). -/
theorem ownStep_write_not_ref {st st' : SemaState} {id : Nat}
    {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hStep : semaStep st (.write id) = some st') :
    b.qual ≠ .ref := by
  simp only [semaStep] at hStep
  simp only [hLook] at hStep
  split at hStep
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true,
      bne_iff_ne] at hCond
    exact hCond.1.2
  · cases hStep

/-- Accepted move into `own` is never of borrowed storage
    (XP3006) and leaves the source moved (XP3001 state). -/
theorem ownStep_moveOwn_owned {st st' : SemaState} {id : Nat}
    {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hStep : semaStep st (.moveOwn id) = some st') :
    b.qual ≠ .ref ∧ b.qual ≠ .mutRef ∧ b.origin = none ∧
      semaLookup st' id = some { b with live := false } := by
  simp only [semaStep] at hStep
  simp only [hLook] at hStep
  split at hStep
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hCond
    refine ⟨?_, ?_, of_decide_eq_true hCond.1.2, ?_⟩
    · intro hq
      rw [hq] at hCond
      simp [flowOk] at hCond
    · intro hq
      rw [hq] at hCond
      simp [flowOk] at hCond
    · injection hStep with hStep
      rw [← hStep]
      simp [semaLookup]
  · cases hStep

/-- A plain copy leaves the source live: value semantics
    by default, no move. -/
theorem ownStep_copyPlain_live {st st' : SemaState} {id : Nat}
    {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hStep : semaStep st (.copyPlain id) = some st') :
    semaLookup st' id = some b ∧ b.live = true := by
  simp only [semaStep] at hStep
  simp only [hLook] at hStep
  split at hStep
  · rename_i hCond
    injection hStep with hStep
    rw [← hStep]
    exact ⟨hLook, hCond⟩
  · cases hStep

/-- Accepted borrow return aliases a borrowed parameter,
    never a local (XP3005). -/
theorem ownStep_returnBorrow_param {st st' : SemaState}
    {id : Nat} {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hStep : semaStep st (.returnBorrow id) = some st') :
    b.isParam = true ∧ (b.qual = .ref ∨ b.qual = .mutRef) := by
  simp only [semaStep] at hStep
  simp only [hLook] at hStep
  split at hStep
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hCond
    exact ⟨hCond.1.2, hCond.2⟩
  · cases hStep

/-- Accepted stored borrow has no borrow in a stored
    position (XP3007 soundness). -/
theorem ownStep_storeBorrow_ok {st st' : SemaState}
    {ty : OwnTy}
    (hStep : semaStep st (.storeBorrow ty) = some st') :
    NoStoredBorrow ty := by
  simp only [semaStep] at hStep
  split at hStep
  · rename_i hCond
    exact (storedOk_iff ty).1.mp hCond
  · cases hStep

/-- An accepted mutable borrow is the only live borrow of
    its origin afterwards. -/
theorem ownStep_borrowMut_unique {st st' : SemaState}
    {id : Nat} {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hStep : semaStep st (.borrowMut id) = some st') :
    ∀ x ∈ st'.borrows, x.1 = semaOrigin id b →
      x = (semaOrigin id b, true) := by
  simp only [semaStep] at hStep
  simp only [hLook] at hStep
  split at hStep
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hCond
    injection hStep with hStep
    rw [← hStep]
    intro x hx hxOrigin
    cases hx with
    | head => rfl
    | tail _ hx =>
        exact absurd hxOrigin
          (anyBorrowOf_false (by simpa using hCond.2) x hx)
  · cases hStep

/-- An accepted shared borrow leaves no mutable borrow of
    its origin live. -/
theorem ownStep_borrowShared_no_mut {st st' : SemaState}
    {id : Nat} {b : SemaBinding}
    (hLook : semaLookup st id = some b)
    (hStep : semaStep st (.borrowShared id) = some st') :
    ∀ x ∈ st'.borrows, x.1 = semaOrigin id b → x.2 = false := by
  simp only [semaStep] at hStep
  simp only [hLook] at hStep
  split at hStep
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hCond
    injection hStep with hStep
    rw [← hStep]
    intro x hx hxOrigin
    cases hx with
    | head => rfl
    | tail _ hx =>
        exact anyMutBorrowOf_false (by simpa using hCond.2) x hx hxOrigin
  · cases hStep

def semaEmpty : SemaState := ⟨[], []⟩

/-- Accepted: shared + shared, then mutable after the
    shared borrows end; plain copy then reuse; move into
    `own` then reinitialise and read. -/
example :
    (semaRun
      [.declare 1 .own false none,
       .borrowShared 1, .borrowShared 1,
       .endBorrow 1 false, .endBorrow 1 false,
       .borrowMut 1, .endBorrow 1 true,
       .copyPlain 1, .read 1,
       .moveOwn 1, .reinit 1, .read 1]
      semaEmpty).isSome = true := by decide

/-- Accepted: write through `mut_ref`, return a borrow of
    a `ref` parameter, store a closure type whose
    parameter is a borrow. -/
example :
    (semaRun
      [.declare 1 .mutRef true (some 9), .write 1,
       .declare 2 .ref true (some 9), .returnBorrow 2,
       .storeBorrow (.closure (.refOf .scalar) .scalar)]
      semaEmpty).isSome = true := by
  simp [semaRun, semaStep, semaLookup, semaEmpty,
    storedOk, boundaryOk, anyBorrowOf]

/-- Rejected: two simultaneous mutable borrows. -/
example :
    semaRun [.declare 1 .own false none,
      .borrowMut 1, .borrowMut 1] semaEmpty = none := by
  decide

/-- Rejected: mutable borrow beside a shared borrow, and
    shared borrow beside a mutable borrow. -/
example :
    semaRun [.declare 1 .own false none,
      .borrowShared 1, .borrowMut 1] semaEmpty = none := by
  decide
example :
    semaRun [.declare 1 .own false none,
      .borrowMut 1, .borrowShared 1] semaEmpty = none := by
  decide

/-- Rejected: writing through a `ref` (XP3003). -/
example :
    semaRun [.declare 1 .ref true (some 9), .write 1]
      semaEmpty = none := by decide

/-- Rejected: moving borrowed storage into `own`
    (XP3006), through either borrow qualifier. -/
example :
    semaRun [.declare 1 .ref true (some 9), .moveOwn 1]
      semaEmpty = none := by decide
example :
    semaRun [.declare 1 .mutRef true (some 9), .moveOwn 1]
      semaEmpty = none := by decide

/-- Rejected: returning a borrow of a local (XP3005), and
    storing a borrow in a field (XP3007). -/
example :
    semaRun [.declare 1 .ref false (some 9), .returnBorrow 1]
      semaEmpty = none := by decide
example :
    semaRun [.storeBorrow (.field (.refOf .scalar))]
      semaEmpty = none := by
  simp [semaRun, semaStep, storedOk]

/-- Rejected: use after move (XP3001 state), and writing
    the owner while a borrow of it is live. -/
example :
    semaRun [.declare 1 .own false none,
      .moveOwn 1, .read 1] semaEmpty = none := by decide
example :
    semaRun [.declare 1 .own false none,
      .borrowShared 1, .write 1] semaEmpty = none := by
  decide


end XPhageCore
