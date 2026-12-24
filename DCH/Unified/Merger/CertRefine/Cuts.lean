module

public import DCH.Unified.Merger.CertRefine.Decomposition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger DCH.Merger.Seeding
open DCH.Merger.Overlay PerturbCmp SymbolicCreate Filter
open FingerTree24Mut (Step)
open scoped Classical

/-- The gap tape of the initial directional sweep contains no old guards. -/
theorem initial_scan {A B : List Point} {ha} {direction : Directional A B ha}
    (run : direction.Runs) :
    (MarkerGap.scan (selectBands direction.out.bands direction.out.selections).1 B).1 =
      direction.out.cuts := by
  have start := run.start
  cases eq : initializeSelected A B with
  | mk op n =>
    cases op with
    | none => simp [initialReal,eq] at start
    | some v =>
      simp only [initialReal,eq,Option.some.injEq] at start
      rw [← start]; rfl

def initCuts : Step CreateRegs 10 := .seq (.clear cInGuards) (.clear cInMarkers)
def initialCutsRoutine : Routine CreateRegs 10 :=
  .seq cGuard (initCuts.toRoutine cGuard) createShortcutsRoutine

private theorem different {i j : Fin 10} (ne : i ≠ j) : cReg i ≠ cReg j := by
  intro eq
  exact ne (Fin.ext (by simpa [cReg] using congrArg Fin.val eq))

theorem initialCutsRoutine_runs (U : Finset Point) (s : Store CreateRegs 10)
    (V : List TaggedPoint) (D : List SymGap) (vs ds : List ℕ)
    (hv : ∀ x ∈ V, x ∈ activePool U) (hd : ∀ g ∈ D, ∀ x ∈ g.points, x ∈ activePool U)
    (vertices : SymPtList s.heap (s.reg cInVertices) V vs)
    (gaps : SymGapList s.heap (s.reg cInGaps) D ds) :
    ∃ t h ads, initialCutsRoutine.Runs s t
        (4 + (V.length + D.length + 1) * createShortcutsUnitClock)
        (s.size + V.length + D.length) ∧
      t.heap = h ∪ s.heap ∧ h.Disjoint s.heap ∧ h.keys = ads.toFinset ∧ ads.Nodup ∧
      h.keys.card = (symGapScan D V).length ∧ h.keys.card ≤ D.length ∧
      SymShortcutList t.heap (t.reg cOutFresh) (symGapScan D V) ads ∧
      ∀ᶠ z in levels, ∀ {A B : List Point} {ha} (direction : Directional A B ha),
        direction.Runs → (∀ g ∈ D, g.denominatorsNeZero z) →
        D.map (·.eval z) = (selectBands direction.out.bands direction.out.selections).1 →
        V.map (·.eval z) = B →
        List.Forall₂ (fun (c : SymShortcut) (k : Shortcut) =>
          k.left = c.left.eval z ∧ k.right = c.right.eval z)
          (symGapScan D V) direction.out.cuts := by
  let u := (s.put cInGuards .nil).put cInMarkers .nil
  have prep : (initCuts.toRoutine cGuard).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp [initCuts,Step.exec,u])).1
  have reg (i : Fin 10) (a : i ≠ 0) (b : i ≠ 1) : u.reg (cReg i) = s.reg (cReg i) := by
    simp [u,Store.put,cInGuards,cInMarkers,different a,different b]
  have empty : SymGuardList s.heap (u.reg cInGuards) [] [] := by
    refine ⟨?_,trivial⟩
    simp [u,Store.put,cInGuards,cInMarkers,different (by decide : (0 : Fin 10) ≠ 1),Arena.front]
  have markers : SymPtList s.heap (u.reg cInMarkers) [] [] :=
    ⟨by simp [u,Store.put,Arena.front],trivial⟩
  obtain ⟨⟨t,saved,h,old,ads,go,heap,_,_,dis,_,_,_,size,keys,nd,len,bound,_,out⟩,_⟩ :=
    createShortcutsRoutine_sound U s.heap [] [] [] [] V vs D ds (by simp) (by simp) hv hd u
      rfl empty markers (by rw [cInVertices,reg 2 (by decide) (by decide)];exact vertices)
      (by rw [cInGaps,reg 3 (by decide) (by decide)];exact gaps)
  have zero : saved = ∅ := by
    have k : saved.keys = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    apply Finmap.ext_lookup
    intro j
    rw [Finmap.lookup_eq_none.mpr (show j ∉ saved from fun m => by
      have := Finmap.mem_keys.mpr m;rw [k] at this;exact Finset.notMem_empty _ this)]
    simp
  have charge : u.size = s.size := rfl
  refine ⟨t,h,ads,(Routine.seq_runs cGuard prep go).mono ?_ ?_,
    by simpa [zero] using heap,dis,keys,nd,len,bound,out,?_⟩
  · simp
  · simp [charge];omega
  filter_upwards [symGapScan_agrees U D V hd hv] with z hz
  intro A B ha direction run den bands points
  have same := hz den
  rw [bands,points,initial_scan run] at same
  exact same

private theorem spine {h base frame : Rows 10} {xs : List SymShortcut} {ads : List ℕ}
    (cells : ShortcutCells base (h ∪ frame) xs ads) (sub : ∀ i ∈ ads, i ∈ h) :
    Spine 2 h (Arena.front ads .nil) ads := by
  induction xs generalizing ads with
  | nil => cases ads with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨⟨r,_,_,lk,_,_,next,_⟩,tail⟩ := cells
      rw [Finmap.lookup_union_left (sub i List.mem_cons_self)] at lk
      exact ⟨rfl,r,lk,next.symm ▸ ih tail (fun j m => sub j (.tail _ m))⟩

def retireCutsRoutine : Routine CreateRegs 10 := freeSpine 2 cOutFresh cFree1 cGuard

theorem retireCutsRoutine_runs {s : Store CreateRegs 10} {h f : Rows 10}
    {xs : List SymShortcut} {ads : List ℕ} (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (keys : h.keys = ads.toFinset) (nd : ads.Nodup)
    (out : SymShortcutList s.heap (s.reg cOutFresh) xs ads) :
    ∃ t, retireCutsRoutine.Runs s t (7*ads.length+3) s.size ∧ t.heap = f := by
  obtain ⟨front,cells⟩ := out
  rw [heap] at cells
  have path : Spine 2 h (s.reg cOutFresh) ads := by
    rw [front]
    exact spine cells (fun i m => Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m))
  obtain ⟨t,run,eq,_⟩ := freeSpine_runs 2 cOutFresh cFree1 cGuard
    (different (by decide)) (different (by decide)) (different (by decide)) heap sep keys nd path
  exact ⟨t,run,eq⟩

end DCH.Unified.Merger.CertRefine.Seed
