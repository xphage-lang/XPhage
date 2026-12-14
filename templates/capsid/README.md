# Capsid project template

Package-style realm declaration: every file starts with

```xphage
realm AeonCoreX::Capsid
```

so its declarations belong to the nested realm
`AeonCoreX::Capsid` (reached from outside as
`AeonCoreX::Capsid::<name>`), and the realm's `pulse main` is
the program entry point — no top-level main wrapper needed.

Build and run:

```sh
xphage build main.xp -o capsid
./capsid
```

Add files by repeating the same first line in each; `~link`
lines may come before or after the realm declaration.
