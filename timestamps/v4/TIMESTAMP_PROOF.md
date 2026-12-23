# Cryptographic Timestamp Proof — paper_boyle-handelman-spectral-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_boyle-handelman-spectral-conjecture (v4)`
- **Proof Package Generated:** `2026-12-23 14:38:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f73d2270e81b6f65174ad9753b77d587e818dabaa97b23e2e5a0f39855d51ba3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:38:04 UTC** (signed by DigiCert, serial `0xA119C24118C08AAEA364228A01CCCB67`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_boyle_handelman_spectral_conjecture_v4.pdf` | 723,110 | `ad92c25b9a925b3bd57818e1667be07dde41f053b701d9d08943aa39a7563dd5` |
| `Goel_boyle_handelman_spectral_conjecture_v4.tex` | 120,863 | `5e62b9462092e87bb06c9f0a1c34737e792f753b137105b7366b10d7dbaeae7a` |
| `Goel_boyle_handelman_spectral_conjecture_v4_source.zip` | 36,293 | `065cbe1eadf59541f9adcd65733c07a2c001a14c3363056e0ed57dd16206732f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f73d2270e81b6f65174ad9753b77d587e818dabaa97b23e2e5a0f39855d51ba3`) at **`2026-12-23 14:38:04 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_boyle_handelman_spectral_conjecture_v4.pdf.tsr` certifies `Goel_boyle_handelman_spectral_conjecture_v4.pdf` (SHA-256 `ad92c25b9a925b3bd57818e1667be07dde41f053b701d9d08943aa39a7563dd5`) at **`2026-12-23 14:38:04 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f73d2270e81b6f65174ad9753b77d587e818dabaa97b23e2e5a0f39855d51ba3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_boyle_handelman_spectral_conjecture_v4.pdf.ots` certifies `Goel_boyle_handelman_spectral_conjecture_v4.pdf` (SHA-256 `ad92c25b9a925b3bd57818e1667be07dde41f053b701d9d08943aa39a7563dd5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25568341
- **GitHub:** https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25568341`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_boyle_handelman_spectral_conjecture_v4.pdf` and `Goel_boyle_handelman_spectral_conjecture_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
