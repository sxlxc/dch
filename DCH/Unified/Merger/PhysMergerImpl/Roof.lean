module

public import DCH.Unified.Merger.PhysMergerImpl.Packet
public import DCH.Unified.Merger.MergerReplace.ReportLink
public import DCH.Machine.ArenaProjection
public import DCH.Unified.Merger.MergerBands.Roof
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair
open MergerBands SymbolicBridgeSearch PointerBridgeSearch
open MergerBands.Update (Edit Query Applied Contact)
open SymbolicApply (ApplyRegs applyLinearConst applyShortcutsRoutine applyShortcutsRoutine_sound)
open SymbolicCreate (CreateRegs)


open SymbolicApply (PatchListRows)
open MergerBands.Update (retireRoof retireRoof_runs Shells)

def sweepRoof : CertRefine.Program :=
  .seq 8 (rCopy 0 (Arena.head 12)) retireRoof

variable {h f out : Rows 10} {ys : List MergerBands.Patch.Entry} {w : Word}

private theorem patch_lift {h g : Rows 10} {w : Word} {xs : List MergerBands.Patch.Entry}
    (a : PatchListRows h w xs)
    (inc : ∀ i ∈ xs.map Prod.fst, g.lookup i = h.lookup i) : PatchListRows g w xs := by
  induction xs generalizing w with
  | nil => cases w <;> exact a
  | cons x xs ih =>
    cases w with
    | nil | scalar => contradiction
    | ptr i =>
      obtain ⟨rfl,r,lk,c,d,t,l,tail,nd⟩ := a
      exact ⟨rfl,r,(inc _ List.mem_cons_self).trans lk,c,d,t,l,
        ih tail (fun j m => inc j (.tail _ m)),nd⟩

private theorem patch_tag {h : Rows 10} {w : Word} {xs : List MergerBands.Patch.Entry}
    (a : PatchListRows h w xs) :
    ∀ i ∈ xs.map Prod.fst, ∃ r x, h.lookup i = some r ∧ r 0 = .scalar x := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    cases w with
    | nil | scalar => contradiction
    | ptr i =>
      obtain ⟨rfl,r,lk,p,_,_,_,tail,_⟩ := a
      intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨r,_,lk,p⟩
      exact ih tail j m

private theorem erase_under (sep : h.Disjoint f) {xs : List ℕ}
    (sub : ∀ i ∈ xs, i ∈ h) :
    Arena.clearedRows (h ∪ f) xs = Arena.clearedRows h xs ∪ f := by
  apply Finmap.ext_lookup
  intro j
  rw [Arena.clearedRows_lookup]
  by_cases m : j ∈ h
  · rw [Finmap.lookup_union_left m]
    by_cases del : j ∈ xs
    · rw [ite_eq_left del,eq_comm,Finmap.lookup_eq_none,Finmap.mem_union]
      rw [← Finmap.mem_keys,Arena.clearedRows_keys]
      exact fun z => sep _ m (z.resolve_left (fun k =>
        (Finset.mem_sdiff.mp k).2 (List.mem_toFinset.mpr del)))
    have keep : j ∈ Arena.clearedRows h xs := by
      rw [← Finmap.mem_keys,Arena.clearedRows_keys]
      exact Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr m,by simpa using del⟩
    rw [Finmap.lookup_union_left keep,Arena.clearedRows_lookup]
  rw [ite_eq_right (fun z => m (sub _ z)),Finmap.lookup_union_right m,Finmap.lookup_union_right]
  rw [← Finmap.mem_keys,Arena.clearedRows_keys]
  exact fun z => m (Finmap.mem_keys.mp (Finset.mem_sdiff.mp z).1)

/-- Sweep a detached working roof in the loader's register bank. The
isolated report and every visible shell retain their exact old rows. -/
theorem sweepRoof_runs {s : Mem} {d : Directory} {loc : LocatorTable} {J : Inputs}
    {ads : List ℕ} {ps : List Point}
    (path : PatchListRows h (s.reg 0) ys)
    (heap : s.heap = h ∪ out ∪ f) (df : h.Disjoint f) (do' : h.Disjoint out)
    (keys : out.keys = ads.toFinset) (pkt : ReportPacket10 d s.heap loc w ps ads)
    (shells : Shells d h loc J) :
    ∃ t g, sweepRoof.Runs s t (4*ys.length+5) s.size ∧
      t.heap = g ∪ out ∪ f ∧ g.Disjoint out ∧ g.Disjoint f ∧
      g.keys = h.keys \ (ys.map Prod.fst).toFinset ∧
      Shells d g loc J ∧ ReportPacket10 d t.heap loc w ps ads := by
  let xs := ys.map Prod.fst
  let u := s.put (Arena.head 12) (s.reg 0)
  have sub (i) (m : i ∈ xs) : i ∈ h := by
    obtain ⟨_,_,lk,_⟩ := patch_tag path _ m
    exact Finmap.mem_of_lookup_eq_some lk
  have all : PatchListRows u.heap (u.reg (Arena.head 12)) ys := by
    rw [show u.reg (Arena.head 12) = s.reg 0 by simp [u,Store.put]]
    apply patch_lift path
    intro i m
    change s.heap.lookup i = _
    rw [heap,rows_union_assoc,Finmap.lookup_union_left (sub i m)]
  obtain ⟨t,go,ht,_⟩ := retireRoof_runs all
  have cut : t.heap = Arena.clearedRows s.heap xs := ht
  have sub' (i) (m : i ∈ Arena.clearedRows h xs) : i ∈ h := by
    rw [← Finmap.mem_keys,Arena.clearedRows_keys] at m
    exact Finmap.mem_keys.mp (Finset.mem_sdiff.mp m).1
  refine ⟨t,Arena.clearedRows h xs,(Routine.seq_runs 8 (rCopy_runs s 0 (Arena.head 12)) go).mono
    (by omega) (max_le le_rfl le_rfl),?_,fun i m => do' _ (sub' i m),
    fun i m => df _ (sub' i m),Arena.clearedRows_keys _ _,?_,?_⟩
  · rw [cut,heap,rows_union_assoc,erase_under (rows_disjoint_union_right.mpr ⟨do',df⟩) sub,
      rows_union_assoc]
  · intro q m
    obtain ⟨r,lk,b⟩ := shells q m
    refine ⟨r,?_,b⟩
    rw [Arena.clearedRows_lookup,ite_eq_right,lk]
    intro z
    obtain ⟨r',_,rd,tag⟩ := patch_tag path _ z
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    simp [tag] at b
  apply Report.movePacket pkt
  intro i m
  have mem : i ∈ out := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
  rw [cut,Arena.clearedRows_lookup,ite_eq_right (fun z => do' i (sub i z) mem)]

end Repair

end DCH.Unified.Merger.PhysMergerImpl
