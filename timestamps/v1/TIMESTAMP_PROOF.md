# Cryptographic Timestamp Proof — paper_grh_real_multiplication_abelian_varieties (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grh_real_multiplication_abelian_varieties (v1)`
- **Proof Package Generated:** `2026-12-20 18:36:41 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `93f591ae92cc59717526787dbbf688b2b80fb704694dab58c7f03efbc97dd62c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 18:36:40 UTC** (signed by DigiCert, serial `0xD1694F6840CA1339DEC86E69F04F13B0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 18:36 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grh_real_multiplication_abelian_varieties_v1.pdf` | 497,815 | `420cd8ca55093c262e064bb18b5453f2738f15e34c688daf52e7da699ca00bc7` |
| `grh_real_multiplication_abelian_varieties_v1.tex` | 73,087 | `743bb11df0641af824f962463f5728b338bb8c928552a6bb0e1f1e14332716fb` |
| `grh_real_multiplication_abelian_varieties_v1_source.zip` | 26,768 | `7eb59651bbe1665fae08276540d5977eb4245221925ad138ed9823e400fbab6f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `93f591ae92cc59717526787dbbf688b2b80fb704694dab58c7f03efbc97dd62c`) at **`2026-12-20 18:36:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grh_real_multiplication_abelian_varieties_v1.pdf.tsr` certifies `grh_real_multiplication_abelian_varieties_v1.pdf` (SHA-256 `420cd8ca55093c262e064bb18b5453f2738f15e34c688daf52e7da699ca00bc7`) at **`2026-12-20 18:36:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `93f591ae92cc59717526787dbbf688b2b80fb704694dab58c7f03efbc97dd62c`) — **Pending Bitcoin confirmation — submitted 2026-12-20 18:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grh_real_multiplication_abelian_varieties_v1.pdf.ots` certifies `grh_real_multiplication_abelian_varieties_v1.pdf` (SHA-256 `420cd8ca55093c262e064bb18b5453f2738f15e34c688daf52e7da699ca00bc7`) — **Pending Bitcoin confirmation — submitted 2026-12-20 18:36 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25459805
- **GitHub:** https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25459805`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grh_real_multiplication_abelian_varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grh_real_multiplication_abelian_varieties_v1.pdf` and `grh_real_multiplication_abelian_varieties_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
