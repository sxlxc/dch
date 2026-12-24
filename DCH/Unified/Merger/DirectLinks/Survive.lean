module

public import DCH.Unified.Merger.DirectLinks.Edges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared
variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h chain rest g f fresh : Rows 10} {root : ℕ} {xs ys : List Site} {a : Site}
  {L : List Point} {c : Splice.Cut} {cs : List Cell} {s : Mem} {ex : Fin 64 → Word}

theorem View.old (v : View d dir I loc side h root xs ys)
    (keep : DirectLinks.Keeps h rest root xs ys) (ma : a ∈ xs ++ ys) :
    ∃ r z, rest.lookup a.addr = some r ∧ r 0 = .ptr (d.base a.point) ∧
      rest.lookup a.cache = some z ∧ z 0 = .scalar a.point.1 := by
  obtain ⟨r,z,l,b,_,k,t⟩ := v.rows a ma
  obtain ⟨u,w⟩ := Merge.in_addresses _ ma
  exact ⟨r,z,(keep _ (.inr u)).trans l,b,(keep _ (.inr w)).trans k,t⟩

theorem survives (rep : DirectLocatorInv d dir I loc phi h) (edit : LegalReplace I side a.point L)
    (gone : a.point ∉ L) (split : h = chain ∪ rest)
    (v : View d dir I loc side h root xs ys) (ma : a ∈ xs)
    (keep : DirectLinks.Keeps h rest root xs ys)
    (ret : Retired rest g root (loc.locate a.point) side xs ys a (d.base a.point)
      (a.point ∈ I.side (!side)) c ex)
    (z : c.Stored g) (keys : g.keys = rest.keys) (res : Result d side L c g f fresh cs s)
    {q : Point} {i : ℕ} (m : q ∈ I.points)
    (hit : ∃ r, rest.lookup i = some r ∧ r 0 = .ptr (d.base q))
    (alive : q ≠ a.point ∨ (i = loc.locate q ∧ q ∈ (I.replace side a.point L).visible)) :
    ∃ r, (fresh ∪ c.after g cs).lookup i = some r ∧ r 0 = .ptr (d.base q) := by
  obtain ⟨r,lk,b⟩ := hit
  obtain ⟨u,w,rd,x,cache,tag⟩ := v.old keep (List.mem_append_left _ ma)
  have away : d.base q ∉ g := by
    rw [← Finmap.mem_keys,keys,Finmap.mem_keys]
    exact fun n => rep.base_disjoint.1 _ m (split.symm ▸ Finmap.mem_union.mpr (.inr n))
  have nc : i ≠ a.cache := by
    intro e;rw [e,cache] at lk
    obtain rfl := Option.some.inj lk
    rw [tag] at b;contradiction
  have old : MergerReplaceCycle.Shared.Keeps rest rest i (d.base q) (r 5) :=
    fun _ => ⟨r,lk,b,rfl⟩
  suffices ∃ row, (fresh ∪ c.after g cs).lookup i = some row ∧
      row 0 = .ptr (d.base q) ∧ row 5 = r 5 from
    this.imp fun _ h => ⟨h.1,h.2.1⟩
  rcases ret with ⟨absent,rfl,y,pub,_⟩|⟨_,_,_,_,_,_,pair,ready,_⟩
  · have nv : i ≠ c.victim := by
      intro e
      rw [e,y.addr,rd] at lk
      obtain rfl := Option.some.inj lk
      have eq := rep.base_disjoint.2 m (Tie.visible_point edit.exposed) (Word.ptr.inj (b.symm.trans x))
      have shown := (alive.resolve_left (not_not.mpr eq)).2
      rw [eq] at shown
      obtain ⟨j,mj⟩ := Tie.side_cases (Tie.visible_point shown)
      by_cases same : j = side
      · exact Tie.erased rep.legal edit gone (same ▸ mj)
      rw [show j = !side by cases j <;> cases side <;> simp_all only [ne_eq,not_true_eq_false,
        Bool.not_true,Bool.not_false],Solo.other_after] at mj
      exact absent mj
    have nf : c.field ≠ 5 := by rw [y.field,slot];split <;> cases side <;> decide
    exact splice_keeps z res nf nv (y.cache ▸ nc) old away
  have nv : i ≠ c.victim := by
    intro eq
    have dead : ∃ u, rest.lookup c.victim = some u ∧ u 0 = .ptr (d.base a.point) := by
      rcases ready.hidden with ⟨_,e⟩|⟨_,e⟩
      · exact ⟨_,e.symm ▸ pair.other.victim,pair.secondBase⟩
      exact ⟨_,e.symm ▸ pair.edited.victim,pair.firstBase⟩
    obtain ⟨t,l,b'⟩ := dead
    rw [eq,l] at lk
    obtain rfl := Option.some.inj lk
    have same := rep.base_disjoint.2 m (Tie.visible_point edit.exposed) (Word.ptr.inj (b.symm.trans b'))
    have pub := (alive.resolve_left (not_not.mpr same)).1
    rw [same] at pub
    have e := pub.symm.trans eq
    rcases ready.hidden with ⟨k,l⟩|⟨k,l⟩
    · exact pair.distinct (k.symm.trans (e.trans l))
    exact pair.distinct (l.symm.trans (e.symm.trans k))
  have n : i ≠ c.cache := by
    obtain ⟨_,_,l,t⟩ := pair.tagged
    intro e;rw [e,ready.cache,l] at lk
    obtain rfl := Option.some.inj lk
    rw [t] at b;contradiction
  exact splice_keeps z res (ready.field ▸ pair.firstField) nv n (ready.preserves _ _ _ old) away

end DCH.Unified.Merger.DirectLinks
