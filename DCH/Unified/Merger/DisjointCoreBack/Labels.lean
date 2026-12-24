module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentCert
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate PerturbCmp Filter
open Incident

def IncidentAt (x : Data) (v : Loc) (i : ℕ) :=
  ∃ s ∈ x.both, i = s.addr ∧ (s.lo.vertex.addr = v.addr ∨ s.hi.vertex.addr = v.addr ∨ v ∈ s.inner)

/-- A preexisting mark can survive only at a site still incident on this vertex. -/
structure Stamps (x : Data) : Prop where
  writes : ∃ (ss : List SiteData) (prior : ℕ → Option ℕ), ss ⊆ x.both ∧
    (∀ v ∈ x.all, v.incident = lookup v.addr (prior v.addr) (batch ss)) ∧
    (∀ v ∈ x.all, ∀ i ∈ prior v.addr, IncidentAt x v i) ∧
    (∀ z ∈ x.both, z ∉ ss → ∀ v ∈ points z, (prior v.addr).isSome)

structure Marks (x : Data) : Prop where
  shortcut : ∀ b, ∀ v ∈ x.lane b, ∀ i ∈ v.shortcut, i ∈ (x.cuts b).map Cut.addr
  owners : ∀ᶠ t in levels, ∀ b, ∀ v ∈ x.lane b, ∀ c ∈ x.cuts b,
    v.shortcut = some c.addr ↔ ∃ k, c.symbolic.evalOption t = some k ∧
      k.height (v.eval t).1 < (v.eval t).2
  brackets : ∀ b, ∀ c ∈ x.cuts b, ∃ a z, Bracket (x.lane b) c a z
  pool : ∀ b, ∀ c ∈ x.cuts b, wellFormedTag c.left.point ∧ wellFormedTag c.right.point

theorem Marks.bracket_at {x : Data} (a : Marks x) :
    ∀ᶠ t in levels, ∀ b, ∀ c ∈ x.cuts b, ∃ l z, l ∈ x.lane b ∧ z ∈ x.lane b ∧
      l.shortcut ≠ some c.addr ∧ z.shortcut ≠ some c.addr ∧
      (c.left.point ∈ (x.lane b).map Loc.point → l.point = c.left.point) ∧
      (c.right.point ∈ (x.lane b).map Loc.point → z.point = c.right.point) ∧
      (∃ v ∈ x.lane b, v.shortcut = some c.addr) ∧
      (∀ v ∈ x.lane b, v.shortcut = some c.addr ↔
        (v.eval t).1 ∈ Set.Ioo (l.eval t).1 (z.eval t).1) := by
  have side (b : Bool) :
      ∀ᶠ t in levels, ∀ c ∈ x.cuts b, ∃ l z, Bracket (x.lane b) c l z ∧
        ∀ v ∈ x.lane b, v.shortcut = some c.addr ↔
          (v.eval t).1 ∈ Set.Ioo (l.eval t).1 (z.eval t).1 := by
    simpa only [List.mem_toFinset] using
      (Filter.eventually_all_finset (x.cuts b).toFinset).mpr (by
        intro c mc
        obtain ⟨l,z,br⟩ := a.brackets b c (List.mem_toFinset.mp mc)
        exact br.run.mono fun _ h => ⟨l,z,br,h.2⟩)
  filter_upwards [side false,side true] with t left right
  intro b c mc
  have one : ∃ l z, Bracket (x.lane b) c l z ∧ ∀ v ∈ x.lane b, v.shortcut = some c.addr ↔
      (v.eval t).1 ∈ Set.Ioo (l.eval t).1 (z.eval t).1 := by
    cases b
    · exact left c mc
    exact right c mc
  obtain ⟨l,z,br,run⟩ := one
  exact ⟨l,z,br.left,br.right,br.neLeft,br.neRight,br.leftTip,br.rightTip,br.nonempty,run⟩

variable {x : Data} {h : Heap} {b : Bool} {v : Loc} {c : Cut} {i : ℕ}

theorem Stamps.incident (a : Stamps x) (files : Log.Files x h) (nd : (x.all.map Loc.addr).Nodup)
    (m : v ∈ x.all) (n : i ∈ v.incident) : IncidentAt x v i := by
  obtain ⟨ss,prior,sub,eq,old,_⟩ := a.writes
  rw [eq v m] at n
  rcases lookup_mem n with hit|k
  · obtain ⟨z,l,rfl,w,mw,addr⟩ := member hit
    obtain ⟨d,md⟩ := Log.group (sub l)
    obtain rfl := List.inj_on_of_nodup_map nd m (inside (files.facts d z md) mw) addr
    refine ⟨_,sub l,rfl,?_⟩
    rcases List.mem_cons.mp mw with rfl|u
    · exact .inl rfl
    rcases List.mem_cons.mp u with rfl|u
    · exact .inr (.inl rfl)
    exact .inr (.inr u)
  exact old _ m i k

theorem Stamps.linked (a : Stamps x) (files : Log.Files x h)
    (s) (m : s ∈ x.both) (w) (n : w ∈ points s) : w.incident.isSome := by
  obtain ⟨ss,prior,_,eq,_,old⟩ := a.writes
  obtain ⟨d,e⟩ := Log.group m
  have fact := files.facts d s e
  rw [eq _ (inside fact n)]
  by_cases hit : s ∈ ss
  · exact lookup_some _ (List.mem_flatMap.mpr ⟨_,hit,covers fact n⟩)
  have prev := old _ m hit _ n
  generalize batch ss = ws
  generalize prior w.addr = y at prev ⊢
  induction ws generalizing y with
  | nil => exact prev
  | cons entry ws ih =>
    cases entry
    rw [lookup];apply ih;split
    · rfl
    exact prev

theorem Marks.shortcut_of_all (a : Marks x)
    (side : ∀ b, ∀ v ∈ x.lane b, v.side = b) (m : v ∈ x.all) (e : i ∈ v.shortcut) :
    i ∈ (x.cuts v.side).map Cut.addr := by
  have part : ∃ b, v ∈ x.lane b :=
    (List.mem_append.mp m).elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩)
  obtain ⟨d,n⟩ := part
  rw [side _ _ n]
  exact a.shortcut d v n i e

end DCH.Unified.Merger.DisjointCoreBack
