# Networking + crypto, next level

Design note for the net/crypt stdlib expansion. Ideas are
implemented in XPhage's own modular style over the existing
xprt primitives; no third-party code was copied. Cryptography
remains OpenSSL EVP only — never hand-rolled primitives.

## Sources (primary)

- RFC 8439, ChaCha20 and Poly1305 for IETF Protocols —
  ChaCha20-Poly1305 AEAD, 256-bit key, 96-bit nonce, 128-bit
  tag, AAD support. OpenSSL `EVP_chacha20_poly1305`
  (docs.openssl.org/3.0/man3/EVP_chacha20/).
- NIST SP 800-38D — AES-GCM; AAD variant added beside the
  existing no-AAD form.
- RFC 5869 — HKDF extract-and-expand over HMAC-SHA256, for
  deriving keys from X25519 shared secrets / master secrets.
- RFC 8018 — PBKDF2-HMAC-SHA256 (interoperability).
- RFC 7914 — scrypt memory-hard password KDF via OpenSSL
  `EVP_PBE_scrypt`; `password_hash`/`password_verify` record
  format `scrypt$n$r$p$salt$hash`, constant-time verify.
- RFC 4226 / RFC 6238 — HOTP/TOTP one-time codes.
- RFC 7519 — JWT; HS256 signing/verification only, fixed
  header, constant-time signature check. Expiry is the
  caller's job on the returned payload.
- FIPS 202 (SHA-3) and RFC 7693 (BLAKE2) digests via
  OpenSSL `EVP_get_digestbyname`.
- WHATWG HTML Standard section 9.2 — Server-Sent Events
  wire format: field lines, blank-line dispatch, comments,
  multi-line data, `id`, `retry`, partial event dropped.
  (html.spec.whatwg.org/multipage/server-sent-events.html)
- RFC 3986 percent-encoding, RFC 7578 multipart/form-data,
  RFC 7617 Basic auth, RFC 6750 Bearer tokens.
- Retry practice: exponential backoff with cap, `Retry-After`
  (RFC 9110) honoured over backoff, only idempotent GET and
  retryable statuses (408/429/5xx subset) retried.

## What landed

crypt (`library/crypt/crypt.xh` + `xprt_crypt_*` in xprt):
`hash_sha3_256/512`, `hash_blake2b512`, `hash_hmac_sha512`,
`aes_encrypt_aad/decrypt_aad`, `chacha_encrypt/decrypt`
(+ key/nonce generators), `hkdf_sha256`, `pbkdf2_sha256`,
`scrypt_derive`, `password_hash/verify`, `crypt_const_time_eq`,
`hotp`, `totp`, `totp_verify`, `jwt_sign_hs256`,
`jwt_verify_hs256`.

net (`library/net/net.xh` + `xprt_net_set_option`):
`tcp_set_nodelay`, `tcp_set_keepalive`, `http_url_encode`,
`http_form_encode`, `http_bearer_header`, `http_basic_header`,
`http_multipart_body`, `net_backoff_ms`, `http_retry_after_ms`,
`http_get_retry`, `RateLimiter` (token bucket),
`CircuitBreaker`, `SseEvent`, `sse_format_event`,
`sse_parse_events`, `sse_send_event`.

Rate limiter and circuit breaker take a caller-supplied
millisecond clock: deterministic in tests, no hidden global
state, consistent with the module's no-global-config rule.

## Honest limits

- No Argon2/bcrypt (not in OpenSSL EVP), no BLAKE3, no
  HTTP/2 or HTTP/3, no TLS client certificates, no SSE
  auto-reconnecting client (parse/format/send + retry pieces
  are provided; the reconnect loop is the caller's).
- JWT is HS256 only; RS256/ES256 verification and `exp`
  enforcement are not built in.
- Binary payloads in crypt still cross as hex strings (the
  documented `str` boundary rule); net payloads are
  binary-safe as before.
