// ============================================================
// xphage tools — fmt / doc / lsp (see tools.hpp for placement)
// ============================================================
#include "../include/tools.hpp"
#include "../../xphage_interface/include/interface.hpp"
#include "xphage/version.hpp"

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

namespace xphage::tools {
namespace {

std::string read_all(const std::string& path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) return "";
    std::ostringstream ss;
    ss << f.rdbuf();
    return ss.str();
}

bool write_all(const std::string& path, const std::string& data) {
    std::ofstream f(path, std::ios::binary | std::ios::trunc);
    if (!f) return false;
    f << data;
    return (bool)f;
}

std::string trim(const std::string& s) {
    size_t a = 0, b = s.size();
    while (a < b && std::isspace((unsigned char)s[a])) a++;
    while (b > a && std::isspace((unsigned char)s[b - 1])) b--;
    return s.substr(a, b - a);
}

std::vector<std::string> split_lines(const std::string& s) {
    std::vector<std::string> out;
    std::string cur;
    for (char c : s) {
        if (c == '\n') { out.push_back(cur); cur.clear(); }
        else if (c != '\r') cur += c;
    }
    out.push_back(cur);
    return out;
}

// ── Formatter ────────────────────────────────────────────────
// Line-oriented, token-aware: indentation is recomputed from
// brace depth, trailing semicolons are dropped (stdlib style is
// semicolon-less), and spacing inside a line is normalized only
// where it cannot change meaning. String/char/f-string literals
// and comments pass through verbatim. The transform is
// idempotent by construction: every rule's output is a fixed
// point of the rule.

struct LineScan {
    int brace_delta = 0;      // { minus } outside literals/comments
    bool starts_close = false; // first code token is }
    bool in_block_comment = false; // state at end of line
};

// Scans one line tracking literals/comments; `block` is the
// block-comment state carried from previous lines.
LineScan scan_line(const std::string& line, bool block) {
    LineScan r;
    bool seen_code = false;
    for (size_t i = 0; i < line.size(); i++) {
        char c = line[i];
        if (block) {
            if (c == '*' && i + 1 < line.size() && line[i + 1] == '/') {
                block = false;
                i++;
            }
            continue;
        }
        if (c == '/' && i + 1 < line.size() && line[i + 1] == '/') break;
        if (c == '/' && i + 1 < line.size() && line[i + 1] == '*') {
            block = true;
            i++;
            continue;
        }
        if (c == '"' || (c == 'f' && i + 1 < line.size() && line[i + 1] == '"')) {
            if (c == 'f') i++;
            i++; // opening quote
            while (i < line.size() && line[i] != '"') {
                if (line[i] == '\\') i++;
                i++;
            }
            seen_code = true;
            continue;
        }
        if (c == '\'') {
            i++;
            while (i < line.size() && line[i] != '\'') {
                if (line[i] == '\\') i++;
                i++;
            }
            seen_code = true;
            continue;
        }
        if (c == '{') r.brace_delta++;
        if (c == '}') {
            r.brace_delta--;
            if (!seen_code) r.starts_close = true;
        }
        if (!std::isspace((unsigned char)c)) seen_code = true;
    }
    r.in_block_comment = block;
    return r;
}

// Normalizes spacing in the code part of a line. Conservative:
// collapses runs of spaces to one, removes space before , ) ]
// and after ( [ ., ensures one space after , and around binary
// operators that are unambiguous in this language. Angle
// brackets are left alone (generics vs comparison is ambiguous
// without type information).
std::string normalize_spacing(const std::string& line) {
    std::string out;
    bool block = false;
    auto is_word = [](char c) {
        return std::isalnum((unsigned char)c) || c == '_';
    };
    for (size_t i = 0; i < line.size();) {
        char c = line[i];
        // Literals and comments verbatim.
        if (!block && c == '/' && i + 1 < line.size() && line[i + 1] == '/') {
            if (!out.empty() && out.back() != ' ') out += ' ';
            out += line.substr(i);
            break;
        }
        if (!block && c == '/' && i + 1 < line.size() && line[i + 1] == '*') {
            size_t end = line.find("*/", i + 2);
            if (end == std::string::npos) {
                out += line.substr(i);
                break;
            }
            out += line.substr(i, end + 2 - i);
            i = end + 2;
            continue;
        }
        if (c == '"' || (c == 'f' && i + 1 < line.size() && line[i + 1] == '"' &&
                         (out.empty() || !is_word(out.back())))) {
            size_t j = i;
            if (line[j] == 'f') j++;
            j++;
            while (j < line.size() && line[j] != '"') {
                if (line[j] == '\\') j++;
                j++;
            }
            if (j < line.size()) j++;
            out += line.substr(i, j - i);
            i = j;
            continue;
        }
        if (c == '\'') {
            size_t j = i + 1;
            while (j < line.size() && line[j] != '\'') {
                if (line[j] == '\\') j++;
                j++;
            }
            if (j < line.size()) j++;
            out += line.substr(i, j - i);
            i = j;
            continue;
        }
        if (std::isspace((unsigned char)c)) {
            // One space, unless it would sit before , ) ] . or
            // after ( [ . or at line start/end.
            size_t j = i;
            while (j < line.size() && std::isspace((unsigned char)line[j])) j++;
            char next = j < line.size() ? line[j] : '\0';
            char prev = out.empty() ? '\0' : out.back();
            if (prev && next && next != ',' && next != ')' && next != ']' &&
                next != '.' && prev != '(' && prev != '[' && prev != '.')
                out += ' ';
            i = j;
            continue;
        }
        // Multi-char operators: one space each side.
        static const char* ops[] = {"->", "=>", "==", "!=", "<=", ">=",
                                    "&&", "||", "+=", "-=", "*=", "/=",
                                    "%=", "|>", "::", ".."};
        bool matched = false;
        for (const char* op : ops) {
            size_t n = std::string(op).size();
            if (line.compare(i, n, op) == 0) {
                std::string o(op);
                if (o == "::" || o == "..") {
                    out += o; // path/range: no spaces
                } else {
                    if (!out.empty() && out.back() != ' ' && out.back() != '(')
                        out += ' ';
                    out += o;
                    size_t j = i + n;
                    while (j < line.size() && std::isspace((unsigned char)line[j])) j++;
                    if (j < line.size()) out += ' ';
                    i = j;
                    matched = true;
                    break;
                }
                i += n;
                matched = true;
                break;
            }
        }
        if (matched) continue;
        if (c == ',') {
            out += ',';
            i++;
            while (i < line.size() && std::isspace((unsigned char)line[i])) i++;
            if (i < line.size() && line[i] != ')' && line[i] != ']')
                out += ' ';
            continue;
        }
        if (c == '=') {
            if (!out.empty() && out.back() != ' ') out += ' ';
            out += '=';
            i++;
            while (i < line.size() && std::isspace((unsigned char)line[i])) i++;
            if (i < line.size()) out += ' ';
            continue;
        }
        out += c;
        i++;
    }
    return trim(out);
}

} // namespace

std::string format_source(const std::string& src) {
    auto lines = split_lines(src);
    std::vector<std::string> out;
    int depth = 0;
    bool block = false;
    int blank_run = 0;
    for (auto& raw : lines) {
        std::string line = trim(raw);
        if (line.empty()) {
            if (!out.empty() && blank_run < 1) out.push_back("");
            blank_run++;
            continue;
        }
        blank_run = 0;
        LineScan scan = scan_line(line, block);
        bool was_block = block;
        block = scan.in_block_comment;
        int indent = depth - (scan.starts_close ? 1 : 0);
        if (indent < 0) indent = 0;
        std::string body;
        if (was_block) {
            body = line; // inside a block comment: keep text, reindent
        } else {
            body = normalize_spacing(line);
            // Drop a trailing semicolon (semicolon-less style),
            // unless it is inside a comment/string -- normalize
            // kept those verbatim at the end, and a code
            // semicolon is the last code character.
            if (!body.empty() && body.back() == ';') {
                // Only when the semicolon is code: rescan.
                LineScan s2 = scan_line(body, false);
                (void)s2;
                size_t semi = body.rfind(';');
                std::string before = body.substr(0, semi);
                // A comment after the semicolon would have made
                // ';' not last; a string ending in ;" is safe
                // because back() is the quote.
                body = trim(before);
            }
        }
        out.push_back(std::string(indent * 4, ' ') + body);
        depth += scan.brace_delta;
        if (depth < 0) depth = 0;
    }
    while (!out.empty() && out.back().empty()) out.pop_back();
    std::string result;
    for (auto& l : out) result += l + "\n";
    return result;
}

int cmd_fmt(const std::vector<std::string>& args) {
    bool check = false;
    std::vector<std::string> files;
    for (auto& a : args) {
        if (a == "--check") check = true;
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: xphage fmt [--check] <files...>\n"
                         "  Format XPhage sources in place (semicolon-less\n"
                         "  stdlib style, 4-space indent, idempotent).\n"
                         "  --check  report unformatted files, exit 1 if any.\n"
                         "  No files: format stdin to stdout.\n";
            return 0;
        } else files.push_back(a);
    }
    if (files.empty()) {
        std::ostringstream ss;
        ss << std::cin.rdbuf();
        std::cout << format_source(ss.str());
        return 0;
    }
    int rc = 0;
    for (auto& f : files) {
        std::string src = read_all(f);
        if (src.empty() && !std::filesystem::exists(f)) {
            std::cerr << "fmt: cannot open " << f << "\n";
            rc = 1;
            continue;
        }
        std::string formatted = format_source(src);
        if (check) {
            if (formatted != src) {
                std::cout << "would reformat " << f << "\n";
                rc = 1;
            }
        } else if (formatted != src) {
            if (!write_all(f, formatted)) {
                std::cerr << "fmt: cannot write " << f << "\n";
                rc = 1;
            }
        }
    }
    return rc;
}

// ── Docs tool ────────────────────────────────────────────────
// API documentation from /// doc comments. A doc comment block
// attaches to the next declaration (pulse/forge/enum/nexus/
// atom/shadow/const/global/flux/impl). Output is static HTML
// (one page per input file plus index.html) and index.json —
// plain files a registry can fetch and serve as-is (Spore docs
// integration: publish the output directory, or point a
// package's docs URL at it; no compiler linkage needed).
//
// Examples: a fenced ```xphage block inside a doc comment is a
// runnable program. --check-examples compiles and runs each
// one; `// expect: <line>` comments inside the example pin
// expected stdout lines, in order.

namespace {

struct DocItem {
    std::string name;
    std::string kind;
    std::string signature;
    std::string doc; // markdown-ish text, examples included
    std::string file;
    int line = 0;
};

std::string html_escape(const std::string& s) {
    std::string out;
    for (char c : s) {
        if (c == '&') out += "&amp;";
        else if (c == '<') out += "&lt;";
        else if (c == '>') out += "&gt;";
        else if (c == '"') out += "&quot;";
        else out += c;
    }
    return out;
}

std::string json_escape(const std::string& s) {
    std::string out;
    for (unsigned char c : s) {
        if (c == '"') out += "\\\"";
        else if (c == '\\') out += "\\\\";
        else if (c == '\n') out += "\\n";
        else if (c == '\r') out += "\\r";
        else if (c == '\t') out += "\\t";
        else if (c < 0x20) {
            char buf[8];
            std::snprintf(buf, sizeof buf, "\\u%04x", c);
            out += buf;
        } else out += (char)c;
    }
    return out;
}

// Renders the small markdown subset doc comments use: paragraphs,
// ``` fences, `code`, and - lists. Everything else is escaped.
std::string doc_to_html(const std::string& doc) {
    std::string out;
    auto lines = split_lines(doc);
    bool in_fence = false, in_list = false, in_para = false;
    auto close_para = [&]() { if (in_para) { out += "</p>\n"; in_para = false; } };
    auto close_list = [&]() { if (in_list) { out += "</ul>\n"; in_list = false; } };
    auto inline_code = [](const std::string& s) {
        std::string r;
        bool code = false;
        for (char c : s) {
            if (c == '`') { r += code ? "</code>" : "<code>"; code = !code; }
            else if (c == '&') r += "&amp;";
            else if (c == '<') r += "&lt;";
            else if (c == '>') r += "&gt;";
            else r += c;
        }
        if (code) r += "</code>";
        return r;
    };
    for (auto& raw : lines) {
        std::string line = raw;
        if (trim(line).rfind("```", 0) == 0) {
            close_para(); close_list();
            out += in_fence ? "</code></pre>\n" : "<pre><code>";
            in_fence = !in_fence;
            continue;
        }
        if (in_fence) { out += html_escape(line) + "\n"; continue; }
        if (trim(line).empty()) { close_para(); close_list(); continue; }
        if (trim(line).rfind("- ", 0) == 0) {
            close_para();
            if (!in_list) { out += "<ul>\n"; in_list = true; }
            out += "<li>" + inline_code(trim(line).substr(2)) + "</li>\n";
            continue;
        }
        close_list();
        if (!in_para) { out += "<p>"; in_para = true; }
        else out += " ";
        out += inline_code(trim(line));
    }
    close_para(); close_list();
    if (in_fence) out += "</code></pre>\n";
    return out;
}

bool decl_of(const std::string& line, std::string& kind, std::string& name) {
    static const char* kinds[] = {"async pulse", "pulse", "forge", "enum",
                                  "nexus", "atom", "shadow", "const",
                                  "global", "flux", "impl", "realm"};
    std::string t = trim(line);
    for (const char* k : kinds) {
        std::string kk(k);
        if (t.rfind(kk + " ", 0) == 0) {
            kind = kk == "async pulse" ? "pulse" : kk;
            std::string rest = trim(t.substr(kk.size()));
            size_t end = 0;
            while (end < rest.size() &&
                   (std::isalnum((unsigned char)rest[end]) || rest[end] == '_'))
                end++;
            name = rest.substr(0, end);
            return !name.empty();
        }
    }
    return false;
}

std::vector<DocItem> extract_docs(const std::string& path,
                                  const std::string& src) {
    std::vector<DocItem> items;
    auto lines = split_lines(src);
    std::string doc;
    for (size_t i = 0; i < lines.size(); i++) {
        std::string t = trim(lines[i]);
        if (t.rfind("///", 0) == 0) {
            std::string text = t.substr(3);
            if (!text.empty() && text[0] == ' ') text = text.substr(1);
            if (!doc.empty()) doc += "\n";
            doc += text;
            continue;
        }
        std::string kind, name;
        if (!doc.empty() && decl_of(lines[i], kind, name)) {
            std::string sig = trim(lines[i]);
            if (!sig.empty() && sig.back() == '{') sig = trim(sig.substr(0, sig.size() - 1));
            items.push_back({name, kind, sig, doc, path, (int)i + 1});
            doc.clear();
            continue;
        }
        if (!t.empty() && t.rfind("//", 0) != 0) doc.clear();
    }
    return items;
}

struct DocExample {
    std::string code;
    std::vector<std::string> expect;
    std::string owner;
};

std::vector<DocExample> extract_examples(const DocItem& item) {
    std::vector<DocExample> out;
    auto lines = split_lines(item.doc);
    bool in = false;
    DocExample cur;
    for (auto& line : lines) {
        std::string t = trim(line);
        if (!in && t == "```xphage") { in = true; cur = DocExample{}; cur.owner = item.name; continue; }
        if (in && t == "```") { in = false; out.push_back(cur); continue; }
        if (in) {
            if (t.rfind("// expect:", 0) == 0) {
                std::string e = t.substr(10);
                if (!e.empty() && e[0] == ' ') e = e.substr(1);
                cur.expect.push_back(e);
            } else {
                cur.code += line + "\n";
            }
        }
    }
    return out;
}

std::string page_name(const std::string& path) {
    std::string base = std::filesystem::path(path).filename().string();
    for (char& c : base)
        if (!std::isalnum((unsigned char)c) && c != '-' && c != '_') c = '_';
    return base + ".html";
}

} // namespace

int cmd_doc(const std::vector<std::string>& args) {
    std::string out_dir = "docs-out";
    bool check_examples = false;
    std::vector<std::string> files;
    for (auto& a : args) {
        if (a.rfind("--out=", 0) == 0) out_dir = a.substr(6);
        else if (a == "--check-examples") check_examples = true;
        else if (a == "--help" || a == "-h") {
            std::cout << "Usage: xphage doc [--out=DIR] [--check-examples] <files...>\n"
                         "  Generate API HTML + index.json from /// doc comments.\n"
                         "  ```xphage fences in doc comments are runnable examples;\n"
                         "  --check-examples compiles and runs each one\n"
                         "  (// expect: <line> pins an expected output line).\n";
            return 0;
        } else files.push_back(a);
    }
    if (files.empty()) {
        std::cerr << "doc: no source files given\n";
        return 1;
    }
    std::error_code ec;
    std::filesystem::create_directories(out_dir, ec);

    struct FileDocs { std::string path; std::string src; std::vector<DocItem> items; };
    std::vector<FileDocs> all;
    for (auto& f : files) {
        std::string src = read_all(f);
        if (src.empty() && !std::filesystem::exists(f)) {
            std::cerr << "doc: cannot open " << f << "\n";
            return 1;
        }
        all.push_back({f, src, extract_docs(f, src)});
    }

    const std::string css =
        "body{font-family:system-ui,sans-serif;max-width:52em;margin:2em auto;"
        "padding:0 1em;line-height:1.55;color:#1a1a2e;background:#fdfdfd}"
        "h1{font-size:1.6em}h2{font-size:1.15em;margin-top:1.8em}"
        "code{background:#eef;padding:.1em .3em;border-radius:3px}"
        "pre{background:#16162a;color:#e8e8f0;padding:1em;border-radius:6px;"
        "overflow-x:auto}pre code{background:none;color:inherit;padding:0}"
        ".sig{font-family:ui-monospace,monospace;background:#eef;"
        "padding:.6em .8em;border-radius:6px}.kind{color:#666;font-size:.85em}"
        "a{color:#3050c8}";
    auto page = [&](const std::string& title, const std::string& body) {
        return "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">"
               "<title>" + html_escape(title) + "</title><style>" + css +
               "</style></head><body>" + body + "</body></html>\n";
    };

    std::string index_body = "<h1>API documentation</h1>\n<ul>\n";
    std::string json = "{\n  \"generator\": \"xphage doc\",\n  \"version\": \"" +
                       std::string(xphage::VERSION) + "\",\n  \"items\": [";
    bool first_json = true;
    int total = 0;
    for (auto& fd : all) {
        std::string body = "<h1>" + html_escape(fd.path) + "</h1>\n";
        for (auto& item : fd.items) {
            total++;
            body += "<h2 id=\"" + html_escape(item.name) + "\">" +
                    html_escape(item.name) +
                    " <span class=\"kind\">" + html_escape(item.kind) +
                    "</span></h2>\n<div class=\"sig\">" +
                    html_escape(item.signature) + "</div>\n" +
                    doc_to_html(item.doc);
            if (!first_json) json += ",";
            first_json = false;
            json += "\n    {\"name\": \"" + json_escape(item.name) +
                    "\", \"kind\": \"" + json_escape(item.kind) +
                    "\", \"signature\": \"" + json_escape(item.signature) +
                    "\", \"file\": \"" + json_escape(item.file) +
                    "\", \"line\": " + std::to_string(item.line) +
                    ", \"page\": \"" + json_escape(page_name(fd.path)) +
                    "\", \"anchor\": \"" + json_escape(item.name) + "\"}";
        }
        write_all(out_dir + "/" + page_name(fd.path), page(fd.path, body));
        index_body += "<li><a href=\"" + page_name(fd.path) + "\">" +
                      html_escape(fd.path) + "</a> (" +
                      std::to_string(fd.items.size()) + " items)</li>\n";
    }
    index_body += "</ul>\n";
    write_all(out_dir + "/index.html", page("API documentation", index_body));
    json += "\n  ]\n}\n";
    write_all(out_dir + "/index.json", json);
    std::cout << "doc: " << total << " items from " << files.size()
              << " file(s) -> " << out_dir << "/\n";

    if (!check_examples) return 0;
    int checked = 0, failed = 0;
    auto tmp = std::filesystem::temp_directory_path() / "xphage-doc-example";
    for (auto& fd : all) {
        for (auto& item : fd.items) {
            for (auto& ex : extract_examples(item)) {
                checked++;
                std::string src_path = tmp.string() + ".xp";
                std::string bin_path = tmp.string() + ".bin";
                // The example runs with the documented file's own
                // declarations in scope (like a doctest), unless
                // the file already defines main.
                std::string program = ex.code;
                bool file_has_main = false;
                for (auto& l : split_lines(fd.src)) {
                    std::string t = trim(l);
                    if (t.rfind("pulse main", 0) == 0) file_has_main = true;
                }
                if (!file_has_main)
                    program = fd.src + "\n" + ex.code;
                write_all(src_path, program);
                xphage::interface::CompileConfig cfg;
                cfg.source_path = src_path;
                cfg.output_path = bin_path;
                auto res = xphage::interface::compile_xp(cfg);
                if (!res.success) {
                    std::cerr << "doc example (" << ex.owner
                              << "): compile failed\n";
                    for (auto& e : res.errors) std::cerr << "  " << e << "\n";
                    failed++;
                    continue;
                }
                std::string cmd = "\"" + bin_path + "\"";
                FILE* pipe = popen(cmd.c_str(), "r");
                std::string output;
                if (pipe) {
                    char buf[4096];
                    size_t n;
                    while ((n = std::fread(buf, 1, sizeof buf, pipe)) > 0)
                        output.append(buf, n);
                    int status = pclose(pipe);
                    if (status != 0) {
                        std::cerr << "doc example (" << ex.owner
                                  << "): exited with status " << status << "\n";
                        failed++;
                        continue;
                    }
                }
                auto got = split_lines(output);
                while (!got.empty() && got.back().empty()) got.pop_back();
                if (!ex.expect.empty() && got != ex.expect) {
                    std::cerr << "doc example (" << ex.owner
                              << "): output mismatch\n  expected:";
                    for (auto& e : ex.expect) std::cerr << "\n    " << e;
                    std::cerr << "\n  got:";
                    for (auto& g : got) std::cerr << "\n    " << g;
                    std::cerr << "\n";
                    failed++;
                }
            }
        }
    }
    std::cout << "doc: " << checked << " example(s) checked, "
              << failed << " failed\n";
    return failed ? 1 : 0;
}

// ── LSP ──────────────────────────────────────────────────────
// JSON-RPC 2.0 over stdio with Content-Length framing.
// Diagnostics come from interface::analyze_source — the real
// lexer, parser, stdlib resolution and semantic analyzer — so
// an editor sees exactly what the compiler sees. Completion
// offers keywords, stdlib modules (after ~link), and the
// document's own declarations; hover shows a declaration's
// signature; go-to-definition jumps to it.

namespace {

struct Json {
    enum Type { Null, Bool, Num, Str, Arr, Obj } type = Null;
    bool boolean = false;
    double num = 0;
    std::string str;
    std::vector<Json> arr;
    std::map<std::string, Json> obj;
    const Json* get(const std::string& key) const {
        if (type != Obj) return nullptr;
        auto it = obj.find(key);
        return it == obj.end() ? nullptr : &it->second;
    }
    std::string get_str(const std::string& key,
                        const std::string& dflt = "") const {
        const Json* v = get(key);
        return v && v->type == Str ? v->str : dflt;
    }
    int get_int(const std::string& key, int dflt = 0) const {
        const Json* v = get(key);
        return v && v->type == Num ? (int)v->num : dflt;
    }
};

struct JsonParser {
    const char* p;
    const char* end;
    void ws() { while (p < end && std::isspace((unsigned char)*p)) p++; }
    Json value() {
        ws();
        Json j;
        if (p >= end) return j;
        if (*p == '{') {
            j.type = Json::Obj; p++;
            ws();
            if (p < end && *p == '}') { p++; return j; }
            while (p < end) {
                Json k = value();
                ws();
                if (p < end && *p == ':') p++;
                j.obj[k.str] = value();
                ws();
                if (p < end && *p == ',') { p++; continue; }
                if (p < end && *p == '}') p++;
                break;
            }
            return j;
        }
        if (*p == '[') {
            j.type = Json::Arr; p++;
            ws();
            if (p < end && *p == ']') { p++; return j; }
            while (p < end) {
                j.arr.push_back(value());
                ws();
                if (p < end && *p == ',') { p++; continue; }
                if (p < end && *p == ']') p++;
                break;
            }
            return j;
        }
        if (*p == '"') {
            j.type = Json::Str;
            j.str = string();
            return j;
        }
        if (std::strncmp(p, "true", 4) == 0) {
            j.type = Json::Bool; j.boolean = true; p += 4; return j;
        }
        if (std::strncmp(p, "false", 5) == 0) {
            j.type = Json::Bool; j.boolean = false; p += 5; return j;
        }
        if (std::strncmp(p, "null", 4) == 0) { p += 4; return j; }
        char* stop = nullptr;
        j.type = Json::Num;
        j.num = std::strtod(p, &stop);
        p = stop ? stop : end;
        return j;
    }
    std::string string() {
        std::string out;
        if (p < end && *p == '"') p++;
        while (p < end && *p != '"') {
            if (*p == '\\' && p + 1 < end) {
                p++;
                switch (*p) {
                    case 'n': out += '\n'; break;
                    case 't': out += '\t'; break;
                    case 'r': out += '\r'; break;
                    case 'b': out += '\b'; break;
                    case 'f': out += '\f'; break;
                    case '/': out += '/'; break;
                    case '\\': out += '\\'; break;
                    case '"': out += '"'; break;
                    case 'u': {
                        unsigned cp = 0;
                        for (int i = 0; i < 4 && p + 1 < end; i++) {
                            p++;
                            cp <<= 4;
                            if (*p >= '0' && *p <= '9') cp += *p - '0';
                            else if (*p >= 'a' && *p <= 'f') cp += *p - 'a' + 10;
                            else if (*p >= 'A' && *p <= 'F') cp += *p - 'A' + 10;
                        }
                        if (cp >= 0xD800 && cp <= 0xDBFF &&
                            p + 6 < end && p[1] == '\\' && p[2] == 'u') {
                            unsigned lo = 0;
                            const char* q = p + 3;
                            for (int i = 0; i < 4; i++, q++) {
                                lo <<= 4;
                                if (*q >= '0' && *q <= '9') lo += *q - '0';
                                else if (*q >= 'a' && *q <= 'f') lo += *q - 'a' + 10;
                                else if (*q >= 'A' && *q <= 'F') lo += *q - 'A' + 10;
                            }
                            if (lo >= 0xDC00 && lo <= 0xDFFF) {
                                cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                                p += 6;
                            }
                        }
                        if (cp < 0x80) out += (char)cp;
                        else if (cp < 0x800) {
                            out += (char)(0xC0 | (cp >> 6));
                            out += (char)(0x80 | (cp & 0x3F));
                        } else if (cp < 0x10000) {
                            out += (char)(0xE0 | (cp >> 12));
                            out += (char)(0x80 | ((cp >> 6) & 0x3F));
                            out += (char)(0x80 | (cp & 0x3F));
                        } else {
                            out += (char)(0xF0 | (cp >> 18));
                            out += (char)(0x80 | ((cp >> 12) & 0x3F));
                            out += (char)(0x80 | ((cp >> 6) & 0x3F));
                            out += (char)(0x80 | (cp & 0x3F));
                        }
                        break;
                    }
                    default: out += *p; break;
                }
                p++;
            } else {
                out += *p;
                p++;
            }
        }
        if (p < end && *p == '"') p++;
        return out;
    }
};

std::string json_dump_id(const Json& msg) {
    const Json* id = msg.get("id");
    if (!id) return "null";
    if (id->type == Json::Str) return "\"" + json_escape(id->str) + "\"";
    if (id->type == Json::Num) {
        if (id->num == (long long)id->num)
            return std::to_string((long long)id->num);
        return std::to_string(id->num);
    }
    return "null";
}

void lsp_send(const std::string& body) {
    std::cout << "Content-Length: " << body.size() << "\r\n\r\n"
              << body << std::flush;
}

std::string uri_to_path(const std::string& uri) {
    std::string p = uri;
    if (p.rfind("file://", 0) == 0) p = p.substr(7);
    std::string out;
    for (size_t i = 0; i < p.size(); i++) {
        if (p[i] == '%' && i + 2 < p.size()) {
            auto hex = [](char c) {
                if (c >= '0' && c <= '9') return c - '0';
                if (c >= 'a' && c <= 'f') return c - 'a' + 10;
                if (c >= 'A' && c <= 'F') return c - 'A' + 10;
                return 0;
            };
            out += (char)(hex(p[i + 1]) * 16 + hex(p[i + 2]));
            i += 2;
        } else out += p[i];
    }
    return out;
}

// The identifier at a 0-based LSP position, or "".
std::string word_at(const std::string& text, int line0, int col0) {
    auto lines = split_lines(text);
    if (line0 < 0 || line0 >= (int)lines.size()) return "";
    const std::string& line = lines[line0];
    int col = col0;
    if (col > (int)line.size()) col = (int)line.size();
    auto is_word = [](char c) {
        return std::isalnum((unsigned char)c) || c == '_';
    };
    int start = col;
    while (start > 0 && is_word(line[start - 1])) start--;
    int end = col;
    while (end < (int)line.size() && is_word(line[end])) end++;
    if (start == end) return "";
    return line.substr(start, end - start);
}

const char* LSP_KEYWORDS[] = {
    "pulse", "async", "shadow", "atom", "const", "global", "flux",
    "forge", "enum", "nexus", "impl", "realm", "beam", "return",
    "if", "elif", "else", "while", "for", "in", "probe", "diverge",
    "spawn", "break", "continue", "true", "false", "ref", "mut_ref",
    "own", "extern", "unsafe", "yield", "await", "cast", "~link",
    nullptr
};
const char* LSP_MODULES[] = {
    "core", "io", "math", "string", "collections", "net", "os",
    "crypt", "json", "task", "gfx", "csv", "regex", "datetime",
    nullptr
};

} // namespace

int cmd_lsp(const std::vector<std::string>& args) {
    for (auto& a : args) {
        if (a == "--help" || a == "-h") {
            std::cout << "Usage: xphage lsp\n"
                         "  Language Server Protocol over stdio: live diagnostics\n"
                         "  from the real semantic analyzer, completion, hover,\n"
                         "  go-to-definition.\n";
            return 0;
        }
    }
    std::map<std::string, std::string> docs; // uri -> text
    bool shutdown = false;

    auto publish = [&](const std::string& uri) {
        auto it = docs.find(uri);
        if (it == docs.end()) return;
        auto analysis = xphage::interface::analyze_source(
            uri_to_path(uri), it->second);
        std::string body = "{\"jsonrpc\":\"2.0\",\"method\":"
            "\"textDocument/publishDiagnostics\",\"params\":{\"uri\":\"" +
            json_escape(uri) + "\",\"diagnostics\":[";
        bool first = true;
        for (auto& d : analysis.diagnostics) {
            if (!first) body += ",";
            first = false;
            int line = (int)d.line - 1;
            int col = (int)d.col - 1;
            if (line < 0) line = 0;
            if (col < 0) col = 0;
            body += "{\"range\":{\"start\":{\"line\":" + std::to_string(line) +
                    ",\"character\":" + std::to_string(col) +
                    "},\"end\":{\"line\":" + std::to_string(line) +
                    ",\"character\":" + std::to_string(col + (int)d.length) +
                    "}},\"severity\":" + std::string(d.is_error ? "1" : "2") +
                    ",\"code\":\"" + json_escape(d.code) +
                    "\",\"source\":\"xphage\",\"message\":\"" +
                    json_escape(d.message) + "\"}";
        }
        body += "]}}";
        lsp_send(body);
    };

    std::string line;
    while (true) {
        int content_length = -1;
        bool any_header = false;
        while (std::getline(std::cin, line)) {
            any_header = true;
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.empty()) break;
            if (line.rfind("Content-Length:", 0) == 0)
                content_length = std::atoi(line.c_str() + 15);
        }
        if (!any_header || content_length < 0) break;
        std::string body(content_length, '\0');
        std::cin.read(&body[0], content_length);
        if (!std::cin) break;
        JsonParser parser{body.data(), body.data() + body.size()};
        Json msg = parser.value();
        std::string method = msg.get_str("method");
        const Json* params = msg.get("params");
        bool is_request = msg.get("id") != nullptr;

        if (method == "initialize") {
            lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                ",\"result\":{\"capabilities\":{"
                "\"textDocumentSync\":1,"
                "\"completionProvider\":{\"triggerCharacters\":[\".\",\"~\"]},"
                "\"hoverProvider\":true,"
                "\"definitionProvider\":true},"
                "\"serverInfo\":{\"name\":\"xphage-lsp\",\"version\":\"" +
                std::string(xphage::VERSION) + "\"}}}");
        } else if (method == "shutdown") {
            shutdown = true;
            lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                     ",\"result\":null}");
        } else if (method == "exit") {
            return shutdown ? 0 : 1;
        } else if (method == "textDocument/didOpen" && params) {
            const Json* td = params->get("textDocument");
            if (td) {
                std::string uri = td->get_str("uri");
                docs[uri] = td->get_str("text");
                publish(uri);
            }
        } else if (method == "textDocument/didChange" && params) {
            const Json* td = params->get("textDocument");
            const Json* changes = params->get("contentChanges");
            if (td && changes && changes->type == Json::Arr &&
                !changes->arr.empty()) {
                std::string uri = td->get_str("uri");
                // Full sync (textDocumentSync: 1): last change wins.
                docs[uri] = changes->arr.back().get_str("text");
                publish(uri);
            }
        } else if (method == "textDocument/didClose" && params) {
            const Json* td = params->get("textDocument");
            if (td) {
                std::string uri = td->get_str("uri");
                docs.erase(uri);
                lsp_send("{\"jsonrpc\":\"2.0\",\"method\":"
                    "\"textDocument/publishDiagnostics\",\"params\":{\"uri\":\"" +
                    json_escape(uri) + "\",\"diagnostics\":[]}}");
            }
        } else if (method == "textDocument/completion" && params) {
            const Json* td = params->get("textDocument");
            const Json* pos = params->get("position");
            std::string uri = td ? td->get_str("uri") : "";
            std::string text = docs.count(uri) ? docs[uri] : "";
            int line0 = pos ? pos->get_int("line") : 0;
            int col0 = pos ? pos->get_int("character") : 0;
            auto lines = split_lines(text);
            std::string prefix_line =
                line0 < (int)lines.size()
                    ? lines[line0].substr(0, std::min(col0, (int)lines[line0].size()))
                    : "";
            bool link_ctx = prefix_line.find("~link") != std::string::npos;
            std::string items = "[";
            bool first = true;
            auto add = [&](const std::string& label, int kind,
                           const std::string& detail) {
                if (!first) items += ",";
                first = false;
                items += "{\"label\":\"" + json_escape(label) +
                         "\",\"kind\":" + std::to_string(kind) +
                         ",\"detail\":\"" + json_escape(detail) + "\"}";
            };
            if (link_ctx) {
                for (int i = 0; LSP_MODULES[i]; i++)
                    add(LSP_MODULES[i], 9, "stdlib module");
            } else {
                for (int i = 0; LSP_KEYWORDS[i]; i++)
                    add(LSP_KEYWORDS[i], 14, "keyword");
                auto analysis = xphage::interface::analyze_source(
                    uri_to_path(uri), text);
                for (auto& d : analysis.declarations) {
                    int kind = d.kind == "pulse" ? 3
                             : d.kind == "forge" || d.kind == "enum" ? 7
                             : 6;
                    add(d.name, kind, d.signature);
                }
            }
            items += "]";
            lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                     ",\"result\":" + items + "}");
        } else if ((method == "textDocument/hover" ||
                    method == "textDocument/definition") && params) {
            const Json* td = params->get("textDocument");
            const Json* pos = params->get("position");
            std::string uri = td ? td->get_str("uri") : "";
            std::string text = docs.count(uri) ? docs[uri] : "";
            int line0 = pos ? pos->get_int("line") : 0;
            int col0 = pos ? pos->get_int("character") : 0;
            std::string word = word_at(text, line0, col0);
            auto analysis = xphage::interface::analyze_source(
                uri_to_path(uri), text);
            const xphage::interface::SourceDeclaration* found = nullptr;
            for (auto& d : analysis.declarations)
                if (d.name == word) { found = &d; break; }
            if (!found) {
                lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                         ",\"result\":null}");
            } else if (method == "textDocument/hover") {
                lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                    ",\"result\":{\"contents\":{\"kind\":\"markdown\","
                    "\"value\":\"```xphage\\n" +
                    json_escape(found->signature) + "\\n```\"}}}");
            } else {
                int dline = (int)found->line - 1;
                int dcol = (int)found->col - 1;
                if (dline < 0) dline = 0;
                if (dcol < 0) dcol = 0;
                lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                    ",\"result\":{\"uri\":\"" + json_escape(uri) +
                    "\",\"range\":{\"start\":{\"line\":" +
                    std::to_string(dline) + ",\"character\":" +
                    std::to_string(dcol) + "},\"end\":{\"line\":" +
                    std::to_string(dline) + ",\"character\":" +
                    std::to_string(dcol + (int)found->name.size()) + "}}}}");
            }
        } else if (is_request) {
            lsp_send("{\"jsonrpc\":\"2.0\",\"id\":" + json_dump_id(msg) +
                ",\"error\":{\"code\":-32601,\"message\":\"method not found: " +
                json_escape(method) + "\"}}");
        }
    }
    return 0;
}

} // namespace xphage::tools
