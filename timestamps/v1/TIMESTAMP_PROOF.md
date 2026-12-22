# Cryptographic Timestamp Proof — paper_strong-tits-4manifolds-higher-rank-cat0 (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_strong-tits-4manifolds-higher-rank-cat0 (v1)`
- **Proof Package Generated:** `2026-12-22 22:38:55 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e9ec042df9c9151b4b44bfada0307c58f7e5aacbbaa3b3b5802f1631452f5679`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 22:38:49 UTC** (signed by DigiCert, serial `0xDC0428FDC90C96CCD00B50717488C15E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 22:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `strong_tits_4manifolds_higher_rank_cat0_v1.pdf` | 540,979 | `912f02d755b4188b3b60eafb20ff672998bcf6e8348bc01d43db2fb79feee19c` |
| `strong_tits_4manifolds_higher_rank_cat0_v1_source.zip` | 27,589 | `207f60746df71a6637445f5e0822017acbb9121cc7cefac1a9b4997c0d5b2b53` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e9ec042df9c9151b4b44bfada0307c58f7e5aacbbaa3b3b5802f1631452f5679`) at **`2026-12-22 22:38:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `strong_tits_4manifolds_higher_rank_cat0_v1.pdf.tsr` certifies `strong_tits_4manifolds_higher_rank_cat0_v1.pdf` (SHA-256 `912f02d755b4188b3b60eafb20ff672998bcf6e8348bc01d43db2fb79feee19c`) at **`2026-12-22 22:38:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e9ec042df9c9151b4b44bfada0307c58f7e5aacbbaa3b3b5802f1631452f5679`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `strong_tits_4manifolds_higher_rank_cat0_v1.pdf.ots` certifies `strong_tits_4manifolds_higher_rank_cat0_v1.pdf` (SHA-256 `912f02d755b4188b3b60eafb20ff672998bcf6e8348bc01d43db2fb79feee19c`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25545946
- **GitHub:** https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25545946`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_strong-tits-4manifolds-higher-rank-cat0`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_strong-tits-4manifolds-higher-rank-cat0 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `strong_tits_4manifolds_higher_rank_cat0_v1.pdf` and `strong_tits_4manifolds_higher_rank_cat0_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
