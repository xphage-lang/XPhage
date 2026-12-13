#!/bin/bash -e
#
# Turns CHANGELOG.md's [Unreleased] section into this release's notes, and
# rewrites CHANGELOG.md so [Unreleased] is emptied out and that content now
# lives under a dated version heading instead. This is the one place
# "how do we turn what's in CHANGELOG.md into a GitHub release body"
# lives — release.yml calls this instead of hand-writing notes inline or
# relying on GitHub's generic auto-generated notes.
#
# Usage:
#   bash scripts/cut-release.sh notes <tag>   # print release-note body
#   bash scripts/cut-release.sh bump  <tag>   # rewrite CHANGELOG.md
#
# "notes" is read-only (safe to call in CI before deciding anything).
# "bump" actually edits CHANGELOG.md and is meant to be committed back
# (see release.yml's "Update CHANGELOG.md" job) — kept separate from
# "notes" so CI can generate+publish the release body without needing to
# have already committed the bump, and so a maintainer can preview "notes"
# locally without touching the file.
#
# If [Unreleased] is empty but a dated [version] section for the tag
# already exists (written during release preparation), that section
# is used instead and "bump" is a no-op — the notes are identical
# either way. Otherwise exits non-zero if [Unreleased] is empty — an empty
# release is almost always a mistake (forgot to update CHANGELOG.md in
# the commit that should have touched it), not something to silently
# publish. release.yml runs "notes" in a preflight job before building
# anything, so an empty [Unreleased] fails in seconds, not after six
# platform builds.
#
# Always invoked via `bash scripts/cut-release.sh ...` (never executed
# directly): the exec bit does not survive zip uploads, and a release
# must not depend on it.

# This script lives in scripts/, one level below the repo root.
cd "$( dirname "${BASH_SOURCE[0]}" )/.."

changelog="CHANGELOG.md"
mode="$1"
tag="$2"

if [ -z "$mode" ] || [ -z "$tag" ]; then
	echo "Usage: $0 <notes|bump> <tag>" >&2
	exit 2
fi

if [ ! -f "$changelog" ]; then
	echo "$changelog not found" >&2
	exit 1
fi

# The version heading written by "bump" is the tag without its leading
# "v" (## [0.1.0] - 2026-12-10), matching the VERSION file's spelling.
version="${tag#v}"

# Dockerfile preflight: the root Dockerfile's XPHAGE_VERSION
# defaults must match the release version. They went stale at
# v0.1.2 (still 0.1.1) because nothing checked them — CI and the
# Docker workflow pass the build argument, so only a plain
# `docker build .` failed. Fail here, in preflight, instead.
if [ -f Dockerfile ]; then
	docker_versions=$(grep -o 'ARG XPHAGE_VERSION=[^ ]*' Dockerfile | cut -d= -f2 | sort -u)
	for dv in $docker_versions; do
		if [ "$dv" != "$version" ]; then
			echo "Dockerfile ARG XPHAGE_VERSION=$dv does not match release version $version — update the Dockerfile defaults and header examples before tagging." >&2
			exit 1
		fi
	done
fi

# Extract everything between "## [Unreleased]" and the next "## [" heading,
# HTML comment block (the "<!-- ## [X.Y.Z] -->" template at the end of the
# file), or end of file — whichever comes first. Deliberately tolerant of
# which sub-sections (Added/Changed/Fixed/...) are present, and of empty
# ones: this is a slice by heading, not a full parse of the Keep a
# Changelog sub-structure, so CHANGELOG.md's authors stay free to omit or
# leave blank sections without this script needing to know the full list
# of valid ones. Empty "### Heading" lines with no bullets under them are
# dropped so the emptiness check below and the published notes aren't
# cluttered with headings that have nothing under them.
unreleased_raw=$(awk '
	/^## \[Unreleased\]/ { capture=1; next }
	/^## \[/ { if (capture) exit }
	/^<!--/ { if (capture) exit }
	capture { print }
' "$changelog")

unreleased_body=$(echo "$unreleased_raw" | awk '
	/^### / {
		if (pending != "") print pending
		pending=$0
		next
	}
	/^[[:space:]]*$/ { print; next }
	{
		if (pending != "") { print pending; pending="" }
		print
	}
')

# Strip leading/trailing blank lines so emptiness-checking and formatting
# below aren't thrown off by incidental whitespace in the source file.
unreleased_trimmed=$(echo "$unreleased_body" | sed -e '/./,$!d' -e ':a' -e '/^\n*$/{$d;N;ba' -e '}')

if [ -z "$(echo "$unreleased_trimmed" | tr -d '[:space:]')" ]; then
	# Release-preparation flow: the [version] section may already be
	# written and dated, with [Unreleased] left empty above it.
	version_body=$(awk -v v="$version" '
		$0 ~ "^## \\[" v "\\]" { capture=1; next }
		/^## \[/ { if (capture) exit }
		/^<!--/ { if (capture) exit }
		capture { print }
	' "$changelog")
	version_trimmed=$(echo "$version_body" | sed -e '/./,$!d' -e ':a' -e '/^\n*$/{$d;N;ba' -e '}')
	if [ -n "$(echo "$version_trimmed" | tr -d '[:space:]')" ]; then
		if [ "$mode" = "notes" ]; then
			echo "$version_trimmed"
		else
			echo "CHANGELOG.md already has a [$version] section — nothing to bump." >&2
		fi
		exit 0
	fi
	echo "CHANGELOG.md's [Unreleased] section is empty and no [$version] section exists — nothing to release." >&2
	echo "Add entries there before tagging, or this release has no changelog." >&2
	exit 1
fi

release_date=$(date +%Y-%m-%d)

case "$mode" in
	notes)
		# The release body proper. release.yml wraps this with the
		# install instructions and asset table, so no footer is added
		# here — what is in [Unreleased] is exactly what ships.
		echo "$unreleased_trimmed"
		;;
	bump)
		# Replace the "## [Unreleased]" heading line with a *fresh, empty*
		# Unreleased heading followed immediately by "## [version] - date"
		# — the body text that used to belong to [Unreleased] is untouched
		# and left exactly where it is in the file, so it now reads as the
		# content of the new version heading instead. Only the heading line
		# itself is replaced; every line after it (the actual entries) is
		# passed through unmodified via awk's default print.
		tmp=$(mktemp)
		awk -v version="$version" -v date="$release_date" '
			/^## \[Unreleased\]/ && !done {
				print "## [Unreleased]"
				print ""
				print "## [" version "] - " date
				done=1
				next
			}
			{ print }
		' "$changelog" > "$tmp"
		mv "$tmp" "$changelog"
		echo "CHANGELOG.md updated: [Unreleased] emptied, content moved under [$version] - $release_date" >&2
		;;
	*)
		echo "Unknown mode: $mode (expected 'notes' or 'bump')" >&2
		exit 2
		;;
esac
