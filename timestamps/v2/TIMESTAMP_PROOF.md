# Cryptographic Timestamp Proof — paper_strong-tits-4manifolds-higher-rank-cat0 (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-tits-4manifolds-higher-rank-cat0 (v2)`
- **Proof Package Generated:** `2026-12-26 05:25:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e7ea0ccb1423cafad3356765f7962ed799dd822de8013dc425061db01cecff1a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 05:25:21 UTC** (signed by DigiCert, serial `0x06E5055B304C727BC646A91465B2DC87`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 05:25 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tits_4manifolds_higher_rank_cat0_v2.pdf` | 548,928 | `5e669611c699cdc3936358b7717ed6845210bad051334d0950e977c0950087c3` |
| `strong_tits_4manifolds_higher_rank_cat0_v2.tex` | 93,964 | `a7d785119992a67df76f3ab127d9881ccde021b783de60d90b8cb5df22917c52` |
| `strong_tits_4manifolds_higher_rank_cat0_v2_source.zip` | 27,719 | `52b243f561143ae112402e4d3213ab9c3669fa1c813f4bde4ac9c502a48bcfc5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e7ea0ccb1423cafad3356765f7962ed799dd822de8013dc425061db01cecff1a`) at **`2026-12-26 05:25:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tits_4manifolds_higher_rank_cat0_v2.pdf.tsr` certifies `strong_tits_4manifolds_higher_rank_cat0_v2.pdf` (SHA-256 `5e669611c699cdc3936358b7717ed6845210bad051334d0950e977c0950087c3`) at **`2026-12-26 05:25:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e7ea0ccb1423cafad3356765f7962ed799dd822de8013dc425061db01cecff1a`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_tits_4manifolds_higher_rank_cat0_v2.pdf.ots` certifies `strong_tits_4manifolds_higher_rank_cat0_v2.pdf` (SHA-256 `5e669611c699cdc3936358b7717ed6845210bad051334d0950e977c0950087c3`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25646320
- **GitHub:** https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25646320`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-tits-4manifolds-higher-rank-cat0 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tits_4manifolds_higher_rank_cat0_v2.pdf` and `strong_tits_4manifolds_higher_rank_cat0_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
