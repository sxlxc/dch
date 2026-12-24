module
public import DCH.Unified.Merger.SpineCore.Create
public import DCH.Unified.Merger.SpineCore.Reclaim
public import DCH.Unified.Merger.DisjointCoreBack.Payment

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.StaticCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open DisjointCore (R_core hregs)
open SpineCore
open TieBookWrapper (Heap Name volume bit Returned values)

/-- The back-stage allowance is `16 * C_back` in `SpineBack.Fees`.
Using its defining expression keeps the static adapter independent of the engine. -/
abbrev minAllowance := max C_spine_create (max C_spine (16 * DisjointCoreBack.C_back))

def lift {R : ℕ} (width : R_core ≤ R) (P : Routine R_core 10) : Routine R 10 :=
  RegisterMap.program P (Fin.castLEEmb width)

def liftCreate {R : ℕ} (width : R_core ≤ R) := lift width createSpineCoreRoutine
def liftReclaim {R : ℕ} (width : R_core ≤ R) := lift width reclaimSpineCoreRoutine

theorem lift_runs {R : ℕ} (width : R_core ≤ R) {P : Routine R_core 10}
    {s : Store R 10} {t : Store R_core 10} {w n : ℕ}
    (run : P.Runs (RegisterMap.gather (Fin.castLEEmb width) s) t w n) :
    (lift width P).Runs s (RegisterMap.store (Fin.castLEEmb width) s.reg t) w n := by
  have go := RegisterMap.runs P (Fin.castLEEmb width) s.reg run
  rw [RegisterMap.store_gather] at go
  exact go

theorem createCore_lifted_runs {R C : ℕ} (width : R_core ≤ R)
    (allowance : max C_spine_create C_spine ≤ C)
    (d : Directory) (I : Inputs) (s : Store R 10) (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, (liftCreate width).Runs s t w (C * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ SpineCoreRep d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w+k ≤ C * volume I := by
  let e := Fin.castLEEmb width
  let v := RegisterMap.gather e s
  obtain ⟨t,r,u,k,h,w,run,root,rep,out,paid⟩ :=
    createSpineCore_runs d I v f a b legal heap ds left right na nb
  have cap := Nat.mul_le_mul_right (volume I) ((le_max_left _ _).trans allowance)
  let z := RegisterMap.store e s.reg t
  have reg (i : Fin R_core) : z.reg (e i) = t.reg i := RegisterMap.inside ..
  refine ⟨z,r,u,k,h,w,(lift_runs width run).mono le_rfl (Nat.add_le_add_right cap _),?_,rep,?_,paid.trans cap⟩
  · exact (reg ⟨9,by have := hregs;omega⟩).trans root
  change Returned _ t.heap h f (z.reg (e ⟨0,by have := hregs;omega⟩)) _
  rw [reg]; exact out

theorem reclaimCore_lifted_runs {R C : ℕ} (width : R_core ≤ R) (allowance : C_spine ≤ C)
    {d r I H u k h} (s : Store R 10) (f : Heap)
    (rep : SpineCoreRep d r I H u k h) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (top : s.reg ⟨9,by have := hregs;omega⟩ = .ptr r) :
    ∃ t w, (liftReclaim width).Runs s t w s.size ∧ t.heap = f ∧
      w ≤ C * (1+h.keys.card) := by
  let v := RegisterMap.gather (Fin.castLEEmb width) s
  obtain ⟨t,w,run,out,paid⟩ := reclaimSpineCore_runs v f rep heap sep top
  exact ⟨_,w,lift_runs width run,out,paid.trans (Nat.mul_le_mul_right _ allowance)⟩

structure RepObligations (C : ℕ) : Prop where
  root_mem : ∀ {d r I H u k h}, SpineCoreRep d r I H u k h → r ∈ h.keys
  live_space : ∀ {d r I H u k h}, SpineCoreRep d r I H u k h → h.keys.card ≤ C * volume I
  base_disjoint : ∀ {d r I H u k h}, SpineCoreRep d r I H u k h →
    (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)
  locator_base : ∀ {d r I H u k h}, SpineCoreRep d r I H u k h →
    ∀ p ∈ I.visible, ∃ row, h.lookup (u p) = some row ∧
      row 0 = .ptr (d.base p) ∧ row 4 = bit (Tie.leader I H p)
  inj_loc : ∀ {d r I H u k h}, SpineCoreRep d r I H u k h → Set.InjOn u (Tie.Book.scope I)
  closed_ptrs : ∀ {d r I H u k h}, SpineCoreRep d r I H u k h →
    ∀ i row, h.lookup i = some row → ∀ j : Fin 10, ∀ a, row j = .ptr a →
      a ∈ h.keys ∨ ∃ p ∈ I.points, a = d.base p
  rep_congr_dir : ∀ {d e r I H u k h}, SpineCoreRep d r I H u k h →
    (∀ p ∈ I.points, e.base p = d.base p) → SpineCoreRep e r I H u k h

theorem repObligations {C : ℕ} (allowance : C_spine ≤ C) : RepObligations C where
  root_mem := SpineCoreRep.root_mem
  live_space a := a.live_space.trans (Nat.mul_le_mul_right _ allowance)
  base_disjoint := SpineCoreRep.base_disjoint
  locator_base := SpineCoreRep.locator_base
  inj_loc := SpineCoreRep.inj_loc
  closed_ptrs := SpineCoreRep.closed_ptrs
  rep_congr_dir := SpineCoreRep.rep_congr_dir

#print axioms createCore_lifted_runs
#print axioms reclaimCore_lifted_runs
#print axioms repObligations

end DCH.Unified.Merger.PhysMergerFinal.StaticCore
