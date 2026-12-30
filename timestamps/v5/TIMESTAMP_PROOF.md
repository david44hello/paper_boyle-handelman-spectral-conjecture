# Cryptographic Timestamp Proof — paper_boyle-handelman-spectral-conjecture (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_boyle-handelman-spectral-conjecture (v5)`
- **Proof Package Generated:** `2026-12-30 12:45:14 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1d82bb7dc37937e1d39b9d1576a3b843248d26dbf54ba4490627bd31e7ae88f0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 12:45:08 UTC** (signed by DigiCert, serial `0x4D3E8FE8AA61050BCE3A02BD39C915B6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 12:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_boyle_handelman_spectral_conjecture_v5.pdf` | 704,402 | `16caedaa899e482c0cc4b77ef0a58b7c8e3d33ad50537a068099fe1972330f44` |
| `Goel_boyle_handelman_spectral_conjecture_v5.tex` | 123,138 | `952f4190ff8d5432bad4d47fb0c7d7da5d387206724b2bfdb841f14ae6b3ec68` |
| `Goel_boyle_handelman_spectral_conjecture_v5_source.zip` | 37,019 | `3a8452a2ac1cf61714b7e74831c96905260bf6ba570d558e892e52129f5a8c10` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1d82bb7dc37937e1d39b9d1576a3b843248d26dbf54ba4490627bd31e7ae88f0`) at **`2026-12-30 12:45:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_boyle_handelman_spectral_conjecture_v5.pdf.tsr` certifies `Goel_boyle_handelman_spectral_conjecture_v5.pdf` (SHA-256 `16caedaa899e482c0cc4b77ef0a58b7c8e3d33ad50537a068099fe1972330f44`) at **`2026-12-30 12:45:08 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1d82bb7dc37937e1d39b9d1576a3b843248d26dbf54ba4490627bd31e7ae88f0`) — **Pending Bitcoin confirmation — submitted 2026-12-30 12:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_boyle_handelman_spectral_conjecture_v5.pdf.ots` certifies `Goel_boyle_handelman_spectral_conjecture_v5.pdf` (SHA-256 `16caedaa899e482c0cc4b77ef0a58b7c8e3d33ad50537a068099fe1972330f44`) — **Pending Bitcoin confirmation — submitted 2026-12-30 12:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25791044
- **GitHub:** https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25791044`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_boyle-handelman-spectral-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_boyle-handelman-spectral-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_boyle_handelman_spectral_conjecture_v5.pdf` and `Goel_boyle_handelman_spectral_conjecture_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
