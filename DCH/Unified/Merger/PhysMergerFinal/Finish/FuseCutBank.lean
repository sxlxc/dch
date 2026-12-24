module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSites
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRetained
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

def CutFields (h : Heap) (c : Cut) : Prop :=
  ∃ r, h.lookup c.addr = some r ∧ ∀ j : Fin 10, 3 ≤ j.val → j.val ≤ 6 →
    r j = cutRow c .nil .nil j

def CutBank (x : Data) (h : Heap) : Prop := ∀ b, ∀ c ∈ x.cuts b, CutFields h c

theorem CutFields.keep (p : CutFields h c) (eq : g.lookup c.addr = h.lookup c.addr) :
    CutFields g c := by unfold CutFields;rw [eq];exact p

theorem Removed.hits {cs' : List Cut} (m : Removed root d h cs gone cs' k)
    (off : c.addr ∉ gone.flatMap Cut.ids) (nr : root ≠ c.addr) (old : CutFields h c) :
    CutFields k c := by
  induction m with
  | init => exact old
  | @drop gone left right h' u prev ih =>
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.mem_append,not_or] at off
    obtain ⟨_,rd,ok⟩ := ih off.1
    obtain ⟨_,lk,keep⟩ := relink_keeps rd nr (left.map Cut.addr).getLast? (right.map Cut.addr).head? d
    exact ⟨_,(after_drop off.2).trans lk,fun j lo hi =>
      (keep j (by omega) (by omega)).trans (ok j lo hi)⟩

theorem cut_body (m : c ∈ x.cuts b) (mi : i ∈ c.ids) : i ∈ x.bodyIds :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mem_pool m,mi⟩))

theorem Removed.bank (m : Removed root d h (x.cuts d) gone cs k)
    (nd : (x.ids root).Nodup) (old : CutBank x h) : CutBank (discard x d cs) k := by
  intro b c mc
  have orig := Relabeled.from_discard m.order mc
  have key := cut_body mc (i:=c.addr) List.mem_cons_self
  have nd' := m.ids.nodup_iff.mpr nd
  exact m.hits (fun n => (List.nodup_append.mp nd').2.2 _ (.tail _ key) _ n rfl)
    (fun e => (List.nodup_cons.mp (List.nodup_append.mp nd').1).1 (e.symm ▸ key))
    (old b c orig)

theorem cut_not_loc (nd : (x.ids root).Nodup) (m : c ∈ x.cuts b) (mi : i ∈ c.ids) :
    i ∉ locKeys x := fun k => awayCuts nd k (List.mem_flatMap.mpr ⟨_,m,mi⟩)

theorem Stripped.bank {f : Heap} (m : Stripped x h root d us gone cs k f)
    (nd : (x.ids root).Nodup) (sub : us ⊆ x.lane d) (old : CutBank x h) :
    CutBank (cleared x d cs us) (cleaned k us) := by
  intro b c mc
  rw [cleared_cuts] at mc
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mc
  have off := cut_not_loc nd (Relabeled.from_discard m.removed.order mz)
    (i:=z.addr) List.mem_cons_self
  exact (m.removed.bank nd old b z mz).keep
    (cleaned_keep (fun n => off (List.mem_append_left _ (List.mem_append_left _
      (List.map_subset _ (subAll sub) n)))))

theorem born_fields {top : Option ℕ} (o : Output h g root d l r us top c) : CutFields g c := by
  obtain ⟨_,sp,block⟩ := o.split
  rw [sp.eq]
  refine ⟨_,TieBookWrapper.rightRead sp.sep block.header,?_⟩
  intro j lo hi
  rw [pin,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  fin_cases j <;> first | rfl | simp at lo hi

theorem Model.bank (m : Model x h root d l r vs gone cs k c g)
    (nd : (x.ids root).Nodup) (old : CutBank x h) : CutBank (result x d cs c vs) g := by
  intro b z mz
  rcases List.mem_append.mp mz with birth|past
  · split at birth
    · exact (List.mem_singleton.mp birth) ▸ born_fields m.out
    contradiction
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp past
  obtain ⟨_,rd,ok⟩ := m.removed.bank nd old b u mu
  have nr : root ≠ u.addr := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸
    cut_body (Relabeled.from_discard m.removed.order mu) List.mem_cons_self)
  obtain ⟨_,lk,keep⟩ := m.out.old rd
  refine ⟨_,lk,?_⟩
  intro j lo hi
  rw [keep,ite_eq_right (by simp [nr,show j ≠ 7 by omega])]
  exact ok j lo hi

theorem AdjacentRun.Processed.bank
    (p : Processed x (rinse h us) root d us dst g t gone)
    (nd : (x.ids root).Nodup) (sub : us ⊆ x.lane d) (old : CutBank x h) : CutBank dst g := by
  have rinsed : CutBank x (rinse h us) := by
    intro b c mc
    exact (old b c mc).keep (rinse_keep (fun n => cut_not_loc nd mc List.mem_cons_self
      (List.mem_append_left _ (List.mem_append_right _ (List.map_subset _ (subAll sub) n)))))
  rcases p.trace with ⟨_,_,rfl,rfl⟩ | ⟨cs,k,m,strip,install⟩
  · exact rinsed
  have cleared_ := Stripped.bank strip nd sub rinsed
  rcases install.born with ⟨_,rfl,rfl⟩|⟨l,mid,r,c,_,_,_,model,rfl,_⟩
  · exact cleared_
  exact Model.bank model strip.state.unique cleared_

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
