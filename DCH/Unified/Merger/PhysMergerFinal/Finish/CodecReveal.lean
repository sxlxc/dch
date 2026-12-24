module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecView
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphOverlay
import Mathlib.Tactic

/-! Recover a full spine overlay from its physical view. The locator rows of a spine overlay are read only. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open SpineCore.Extract
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}

open GraphRows

theorem projected_mask (live : LiveGraph x root base outer tab)
    (ov : Mask outer logical (schedule x)) (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (old : Packed D outer g) (mask : Packed D logical actual) :
    Mask g actual (schedule x) := by
  refine ⟨by rw [mask.keys,old.keys,ov.keys],?_⟩
  intro i r rd
  rw [old.lookup] at rd
  obtain ⟨row,lk,rfl⟩ := Option.map_eq_some_iff.mp rd
  by_cases yes : D i
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (loc _ yes)
    exact ⟨_,mask.read (view_read_mask live.view ov mv lk),fun _ => .inl rfl⟩
  rw [compress_keep yes]
  obtain ⟨t,read,fields⟩ := ov.rows _ _ lk
  exact ⟨_,(mask.keep yes).trans read,by rw [old.keys];exact fields⟩

theorem restore_mask (live : LiveGraph x root base outer tab)
    (view : ViewGraph x root base g tab)
    (ov : Mask g actual (schedule x)) (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (old : Packed D outer g) :
    ∃ logical, Mask outer logical (schedule x) ∧ Packed D logical actual := by
  let fix (i : ℕ) (r : Row) := if D i then (outer.lookup i).getD r else r
  let logical := mapped actual actual.keys.toList fix
  have keys : logical.keys = actual.keys := by simp [logical,mapped_keys]
  have read (i : ℕ) (r : Row) (rd : actual.lookup i = some r) :
      logical.lookup i = some (fix i r) :=
    mapped_read _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))) rd
  have at_ (i : ℕ) (yes : D i) : ∃ r, outer.lookup i = some r ∧
      logical.lookup i = some r ∧ actual.lookup i = some (compress D i r) := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (loc _ yes)
    obtain ⟨_,_,rd,_⟩ := live.graph.baseRows mv
    have a := live.placed.loc _ (List.mem_toFinset.mpr mv) _ rd
    have b := view_read_mask view ov mv (old.read a)
    exact ⟨_,a,by rw [read _ _ b]; simp [fix,yes,a],b⟩
  have keep (i) (no : ¬D i) : logical.lookup i = actual.lookup i := by
    cases e : actual.lookup i with
    | none =>
      rw [Finmap.lookup_eq_none,←Finmap.mem_keys,keys,Finmap.mem_keys]
      exact Finmap.lookup_eq_none.mp e
    | some r => rw [read _ _ e]; simp [fix,no]
  refine ⟨logical,⟨keys.trans (ov.keys.trans old.keys),?_⟩,⟨?_⟩⟩
  · intro i r rd
    by_cases yes : D i
    · obtain ⟨q,lk,back,_⟩ := at_ i yes
      cases Option.some.inj (lk.symm.trans rd)
      exact ⟨_,back,fun _ => .inl rfl⟩
    obtain ⟨q,lk,same⟩ := ov.rows _ _ ((old.keep yes).trans rd)
    rw [old.keys] at same
    exact ⟨_,(keep _ yes).trans lk,same⟩
  intro i
  by_cases yes : D i
  · obtain ⟨q,_,lk,hit⟩ := at_ i yes
    rw [lk,Option.map_some,hit]
  rw [keep _ yes]
  cases actual.lookup i <;> simp [compress,yes]

theorem restore_overlay (live : LiveGraph x root base outer tab)
    (view : ViewGraph x root base g tab)
    (ov : SpineOverlay x g actual) (loc : ∀ i, D i → i ∈ x.all.map Loc.addr)
    (old : Packed D outer g) :
    ∃ logical, SpineOverlay x outer logical ∧ Packed D logical actual := by
  obtain ⟨logical,full,mask⟩ := restore_mask live view ov.toMask loc old
  have off (i) (m : i ∈ area x) : logical.lookup i = actual.lookup i :=
    (mask.keep (off_area live.graph loc m)).symm
  have cache (v) (m : v ∈ x.all) : logical.lookup v.cache = actual.lookup v.cache :=
    off _ (show _ from
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))
  have site (z) (m : z ∈ x.both) (i) (n : i ∈ z.ids) : logical.lookup i = actual.lookup i :=
    off _ (show _ from
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,n⟩)))
  refine ⟨logical,⟨full,ov.nonempty,ov.streams,?_,?_,?_,?_⟩,mask⟩
  · intro pre z post span
    have m : z ∈ spine x := by simp [span]
    rw [site z ((Init.spine_scan x).sub m) z.addr (by simp [SiteData.ids])]
    exact ov.links _ _ _ span
  · intro d c mc
    obtain ⟨a,b,br,_,rd,e⟩ := ov.endpoints d c mc
    have m : c ∈ x.cuts false ++ x.cuts true := by cases d <;> simp [mc]
    exact ⟨a,b,br,_,(off _ (show _ from (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,List.mem_cons_self⟩))))).trans rd,e⟩
  · intro v mv
    rw [cache v mv];exact ov.caches _ mv
  filter_upwards [ov.geometry] with τ geo
  intro A cert
  obtain ⟨c,a⟩ := geo A cert
  refine ⟨c,a.order,a.bounds,?_,?_,?_⟩
  · intro d P v mv pin range forward
    rw [cache _ (inAll mv)]
    exact a.pins d P _ mv pin range forward
  · intro z m o mo
    rw [site z m o.addr (by simp [SiteData.ids,show z.owner = some o from mo])]
    exact a.owners _ m _ mo
  intro v m
  rw [cache _ m]
  exact a.assigned _ m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
