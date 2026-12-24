module

public import DCH.Unified.Merger.PhysMergerImpl.Representation
public import DCH.Unified.Merger.MergerReplace.Release
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

private theorem releaseCost (k x l r c : ℕ) (h : k ≤ c*(1+x)) :
    9+1+(7*r+3+1+(7*l+3+1+k)) ≤ (c+1024)*(1+(r+(l+x)+1)) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at h ⊢
  omega

theorem reclaim_runs_low (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (s : State) (owned frame : Rows 10)
    (rep : PhysRep d dir I loc phi owned)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (ptr : s.reg 9 = .ptr dir) :
    ∃ t work, reclaimFullRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ C * (1 + owned.keys.card) := by
  obtain ⟨root,x,l,r,xs,ys,b,a,c,dr,dl,n,rfl⟩ := rep.parts
  have nf : dir ∉ frame := sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have df : (r ∪ (l ∪ x)).Disjoint frame := fun _ m => sep _ (Finmap.mem_insert.mpr (.inr m))
  obtain ⟨rf,lf,xf⟩ := (show r.Disjoint frame ∧ l.Disjoint frame ∧ x.Disjoint frame by
    simpa only [rows_disjoint_union_left] using df)
  rw [← rows_insert_union nf] at heap
  obtain ⟨u,go,hu,root',left,right⟩ := Search.detach_runs heap
    (fun m => (Finmap.mem_union.mp m).elim n nf) ptr
  rw [rows_union_assoc] at hu
  obtain ⟨v,one,hv,_,_,save⟩ := freeSpine_runs 4 12 13 8 (by decide) (by decide) (by decide)
    hu (rows_disjoint_union_right.mpr ⟨dr,rf⟩) c.keys c.nd (by rw [right];exact c.spine)
  rw [rows_union_assoc] at hv
  obtain ⟨w,two,hw,_,_,keep⟩ := freeSpine_runs 4 11 13 8 (by decide) (by decide) (by decide)
    hv (rows_disjoint_union_right.mpr ⟨dl,lf⟩) a.keys a.nd
      (by rw [save 11 (by decide) (by decide) (by decide),left];exact a.spine)
  obtain ⟨t,k,run,out,cost⟩ := reclaimIndexRoutine_runs d root I loc phi w x frame b hw xf
    (by rw [keep 9 (by decide) (by decide) (by decide),save 9 (by decide) (by decide) (by decide),root'])
  have su := go.output_size
  have sv := one.output_size
  have sw := two.output_size
  refine ⟨t,_,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8 two run))).mono
    le_rfl (by omega),out,?_⟩
  rw [keys_insert_card_of_notMem _ (fun m => n (Finmap.mem_keys.mp m)),rows_union_card dr,
    rows_union_card dl,c.keys,a.keys,List.toFinset_card_of_nodup c.nd,List.toFinset_card_of_nodup a.nd]
  exact releaseCost _ _ _ _ _ cost


end DCH.Unified.Merger.PhysMergerImpl
