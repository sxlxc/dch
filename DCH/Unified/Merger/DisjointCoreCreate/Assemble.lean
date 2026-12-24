module
public import DCH.Unified.Merger.DisjointCoreCreate.Targets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split)
open DCH.JoinDelete.Physical (Directory)
variable {x : DisjointCore.Data} {h f : Heap} {xs ys out : List Loc} {s : Store R_core 10}
  {d : Directory} {I : Inputs}

theorem Bare.assembled (a : Bare x) (l : ∀ b, Lane x h b) (nd : (ids x.hull).Nodup)
    (inv : Inventory h x.bodyIds) (own : children.owns (headerRow x) h) :
    Assembled x h := by
  have mem {i} (m : i ∈ x.bodyIds) : i ∈ h.keys := inv.keys.symm ▸ List.mem_toFinset.mpr m
  refine ⟨l,a.resident h,inv.simple,inv.keys,own,a.hull,nd,?_,?_,?_,
    fun j _ p => mem (a.heads j _ p)⟩
  · intro v mv i mi
    rw [(a.clean _ mv).1] at mi
    contradiction
  · intro v mv i mi
    rw [(a.clean _ mv).2] at mi
    contradiction
  intro i r lk j u ptr
  have hit := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [inv.keys,List.mem_toFinset,a.ids_eq,List.mem_append,List.mem_append] at hit
  have side (v : Loc) (mv : v ∈ x.all) : ∃ b, v ∈ x.lane b := by
    rcases List.mem_append.mp mv with m|m
    · exact ⟨false,m⟩
    exact ⟨true,m⟩
  rcases hit with (m|m)|m
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,hv⟩ := side v mv
    exact (loc_target a (l b) hv lk ptr).imp mem (fun e => ⟨v,mv,rfl,e⟩)
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,hv⟩ := side v mv
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hv
    have eq := (l b).cells k hk |>.2.2.1
    obtain rfl := Option.some.inj (lk.symm.trans eq)
    fin_cases j <;> simp [cacheRow,TieBookWrapper.bit] at ptr
    exact .inl (mem (ptr ▸ (refs (inAll hv)).1))
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,hv⟩ := side v mv
  exact .inl (mem (node_target (l b) hv lk ptr))

theorem assemble (p : Pair d I f s xs ys) (a : Hull I xs ys out) (dir : DirStored10 d f I.points) :
    let x := scanned xs ys out
    ∃ z, Split (doubly s.heap out) z f ∧ Assembled x z ∧ Bases d I x z := by
  obtain ⟨z,part,inv,own⟩ := inventory (partition p a) out
  have empty := bare p a
  exact ⟨_,part,empty.assembled (fun b => lane_owned part inv empty (lanes p a b))
    a.simple inv own,bases_owned p dir part.sep⟩

/-- The four source heads and the visible head occupy the root's ports.
Archive and shortcut ports are initially vacant. -/
def arrange : Step 35 10 := .seqList [.copy 0 1,.copy 17 0,.copy 18 2,.copy 10 3,
  .clear 4,.clear 5,.clear 6,.clear 7,.copy 20 8]

theorem arrange_runs {t : Store R_core 10} (p : Pair d I f s xs ys)
    (top : (wide t).reg 20 = first out)
    (keep : ∀ i : Fin 35, i.val < 19 → (wide t).reg i = (wide s).reg i) :
    ∃ u, ((arrange.toRoutine 8).bank spare).Runs t u 17 t.size ∧
      u.heap = t.heap ∧ Heads (small u) (scanned xs ys out) := by
  obtain ⟨_,l,r⟩ := p.lanes
  let v := wide t
  let w := ((((((((v.put 1 (v.reg 0)).put 0 (v.reg 17)).put 2 (v.reg 18)).put 3
    (v.reg 10)).put 4 .nil).put 5 .nil).put 6 .nil).put 7 .nil).put 8 (v.reg 20)
  have go : (arrange.toRoutine 8).Runs v w 17 t.size := (Step.sound _ _ rfl).1
  have run := (arrange.toRoutine 8).bank_runs (t.extra (R:=35) (K:=spare)) go
  rw [show v.extend (t.extra (R:=35) (K:=spare)) = t from Store.extend_base t] at run
  refine ⟨_,run,rfl,?_⟩
  intro i
  have eq : small (w.extend (t.extra (R:=35) (K:=spare))) = w.base (R:=16) (K:=19) := by
    unfold small;rw [Store.base_extend]
  rw [eq]
  fin_cases i <;> simp +decide [Store.base,Store.put,w,v,keep,top,l.head,l.index,r.head,r.index] <;> rfl

end DCH.Unified.Merger.DisjointCoreCreate
