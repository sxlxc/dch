module
public import DCH.Unified.Merger.SpineCore.CutSweep
public import DCH.Unified.Merger.SpineCore.Locators
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
open DisjointCoreFront
variable {x : Data} {g h base f : Heap} {r i : ℕ} {tab : IncidentTable}
  {d : Bool} {v a b : Loc} {c : Cut} {J : Inputs} {τ : Params}

theorem target (graph : Graph x r base) (m : v ∈ x.lane d) (e : v.shortcut = some i) :
    ∃ c ∈ x.cuts d, c.addr = i := by
  have hit := graph.shortcut _ (inAll m) _ e
  rw [lane_side graph m] at hit
  exact List.mem_map.mp hit

theorem viewCutRow {k : Heap} (live : ViewGraph x r h g tab) (sp : Split k g f) (mc : c ∈ x.cuts d) :
    ∃ before tail, k.lookup c.addr = some (cutRow c before tail) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mc
  have lk := ((live.graph.lanes d).cut i hi).2.2
  exact ⟨_,_,sp.read (live.cut_keep
    (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩) lk)⟩

theorem permit (live : ViewGraph x r base g tab) (m : v ∈ x.all)
    (j : Fin 10) (bound : j = 8 ∨ j = 9) (i) (e : v.shortcut = some i) :
    Allowed g (schedule x) i j := by
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (live.graph.shortcut _ m i e)
  obtain ⟨u,w,lk⟩ := viewCutRow live (TieBookWrapper.Split.mk Finmap.union_empty.symm
    (rows_disjoint_comm (TieBookWrapper.emptySep _))) mc
  have patch : (⟨c.addr,8,9⟩ : Patch) ∈ (jobs x v.side .cut).map Phase.cut.patch :=
    List.mem_map.mpr ⟨cutEntry c,List.mem_map_of_mem mc,rfl⟩
  refine ⟨by omega,⟨_,lk,by rcases bound with rfl|rfl <;> rfl⟩,⟨c.addr,8,9⟩,?_,rfl,bound⟩
  cases eq : v.side <;> rw [eq] at patch <;> simp only [schedule,List.mem_append] <;> tauto

theorem validView (live : ViewGraph x r base g tab) (m : v ∈ x.all) : Valid g v.shortcut :=
  fun _ e => (permit live m 8 (.inl rfl) _ e).mem

theorem valid (live : LiveGraph x r base g tab) (m : v ∈ x.all) : Valid g v.shortcut :=
  validView live.view m

theorem cacheView (live : ViewGraph x r base g tab) (m : v ∈ x.all) : Valid g (some v.cache) := by
  rintro _ e
  obtain rfl := Option.some.inj e
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some
    (live.placed.cache v (List.mem_toFinset.mpr m)))

theorem cache (live : LiveGraph x r base g tab) (m : v ∈ x.all) : Valid g (some v.cache) :=
  cacheView live.view m

theorem pairView (live : ViewGraph x r base g tab) (ma : a ∈ x.all) (mb : b ∈ x.all)
    (mask : Mask g h (schedule x)) {k : Heap} (sp : Split k h f) :
    Split (update k a b) (update h a b) f ∧ Mask g (update h a b) (schedule x) := by
  unfold update
  split
  · exact ⟨sp,mask⟩
  have first := separate sp mask (validView live mb) 8 (.ptr a.cache)
  have one := install mask (permit live mb 8 (.inl rfl)) (cacheView live ma)
  exact ⟨separate first one (validView live ma) _ _,
    install one (permit live ma 9 (.inr rfl)) (cacheView live mb)⟩

theorem pair (live : LiveGraph x r base g tab) (ma : a ∈ x.all) (mb : b ∈ x.all)
    (mask : Mask g h (schedule x)) {k : Heap} (sp : Split k h f) :
    Split (update k a b) (update h a b) f ∧ Mask g (update h a b) (schedule x) :=
  pairView live.view ma mb mask sp

theorem result {K : Finset Point} {u : Name} (live : LiveGraph x r base g tab)
    (logic : Logical x J K u) (m : Mask g h (schedule x)) (mc : c ∈ x.cuts d) :
    ∃ a b, DisjointCore.Bracket (x.lane d) c a b ∧
      ∃ row, (sweep h (x.lane d)).lookup c.addr = some row ∧
        row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache := by
  obtain ⟨_,_,lk⟩ := live_cut_row live (TieBookWrapper.Split.mk Finmap.union_empty.symm
    (rows_disjoint_comm (TieBookWrapper.emptySep _))) mc
  obtain ⟨_,rd,_⟩ := m.read lk
  obtain ⟨q,atq,l,u⟩ := sweep_row rd (x.lane d)
  obtain ⟨_,pad,cert,_⟩ := logic.geometry.exists
  obtain ⟨one,two⟩ := bracket (cert.directions d).bare pad.legal mc
  obtain ⟨a,_,p,e,left⟩ := l.resolve_left (fun n => n.1 one)
  obtain ⟨_,b,z,t,right⟩ := u.resolve_left (fun n => n.1 two)
  exact ⟨_,_,stored_bracket logic.bare p e z t mc,q,atq,left,right⟩

end Ends

end DCH.Unified.Merger.SpineCore.Init
