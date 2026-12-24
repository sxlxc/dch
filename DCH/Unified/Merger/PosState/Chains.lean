module

public import DCH.Unified.Merger.PosState.Chain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Shrink
open PerturbCmp Release
variable {d : Directory} {xs : List Cell} {h g : Rows 10} {tag : Tag} {ps : List Point}

theorem chain_of_rep (a : ChainRep d tag ps xs h) : Chain tag xs h := by
  let k := cache h
  have rows (c) (m : c ∈ xs) : ∃ w, h.lookup c.addr = some (locatorRow c.base (k c) w) ∧
      h.lookup (k c) = some (pointRow c.point tag) := by
    obtain ⟨i,w,l,r⟩ := a.rows _ m
    have eq : k c = i := by simp [k,cache,l,locatorRow]
    exact ⟨w,by rw [eq];exact ⟨l,r⟩⟩
  have keys : (ids k xs).toFinset = h.keys := by
    ext i
    simp only [ids,List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨c,m,rfl|rfl⟩
      · exact a.mem m
      obtain ⟨_,_,l⟩ := rows _ m
      exact Finmap.mem_of_lookup_eq_some l
    intro m
    obtain ⟨c,mc,rfl|⟨w,l⟩⟩ := a.cover _ m
    · exact ⟨c,mc,.inl rfl⟩
    exact ⟨c,mc,.inr (by simp [k,cache,l,locatorRow])⟩
  have len (ys) : (ids k ys).length = 2*ys.length := by
    induction ys with
    | nil => rfl
    | cons c cs ih =>
      change (c.addr :: k c :: ids k cs).length = _
      rw [List.length_cons,List.length_cons,ih,List.length_cons];omega
  have nd : (ids k xs).Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(ids k xs : Multiset ℕ))).mp
    simpa using (show (ids k xs).toFinset.card = (ids k xs).length by
      rw [keys,a.size,len,← a.points,List.length_map])
  obtain ⟨g,chain,kg,inc⟩ := build k a.links rows nd
  have eq : g = h := by
    apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ g
    · obtain ⟨r,l⟩ := Finmap.mem_iff.mp m
      exact l.trans (inc _ _ l).symm
    have no : i ∉ h := by rw [← Finmap.mem_keys,← keys,← kg,Finmap.mem_keys];exact m
    rw [Finmap.lookup_eq_none.mpr m,Finmap.lookup_eq_none.mpr no]
  exact eq ▸ chain

theorem switch {a b : ℕ} {x y : Row} (ne : a ≠ b) :
    (h.insert a x).insert b y = (h.insert b y).insert a x := by
  apply Finmap.ext_lookup
  intro i
  by_cases e : i = a
  · subst i;simp [ne]
  by_cases p : i = b
  · subst i;simp [ne.symm]
  simp [p,e]

theorem eraseNew {i : ℕ} {r : Row} (free : i ∉ h) : (h.insert i r).erase i = h := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr free]
  simp [e]

theorem overwrite {i : ℕ} {r v : Row} : (h.insert i r).insert i v = h.insert i v := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;simp
  simp [e]

theorem insRight {i : ℕ} {r : Row} (free : i ∉ h) :
    (h ∪ g).insert i r = h ∪ g.insert i r := by
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = i
  · subst j;rw [Finmap.lookup_insert,Finmap.lookup_union_right free,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ e]
  by_cases m : j ∈ h
  · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m]
  rw [Finmap.lookup_union_right m,Finmap.lookup_union_right m,Finmap.lookup_insert_of_ne _ e]

end Shrink

end DCH.Unified.Merger.PosState
