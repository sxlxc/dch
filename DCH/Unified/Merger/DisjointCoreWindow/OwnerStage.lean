module
public import DCH.Unified.Merger.DisjointCoreWindow.Coverage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def prepareAndClearOwnersRoutine : Routine R_win 10 :=
  .seq (Fin.castAdd spare (8 : Fin 124)) prepareAndReadRoutine clearOwnersRoutine

def selected (s : Store R_win 10) (i : ℕ) :=
  (∃ j, (mainBank s).reg (headerPort j) = .ptr i) ∨
    Word.ptr i ∈ windowResults (hitBank (detailBank s))

def relevant (x : Data) (lo v hi : Loc) (i : ℕ) :=
  (∃ z ∈ x.both, ∃ o ∈ z.owner, o ∈ damageOwners x lo v hi ∧ i = z.addr) ∨
    wingAffected x false lo i ∨ affected x v i ∨ wingAffected x true hi i

structure OwnerStage (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (cost : ℕ) (b : Bool) (p : Point) (pkt : Word) (h f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (s : Store R_win 10) : Prop where
  history : ∃ v w, w.keys = h.keys ∧ CoreRep D r I K u cost w ∧
    PreparedWindow D r I K u cost b p pkt w f x a lo hi (mainBank v) ∧
    DirectRead x a lo hi (detailBank v) ∧ OwnersCleared x lo a.pivot hi r w f (mainBank s)
  origin : ∃ before tab old, LiveGraph before r old h tab ∧ before.lane = x.lane ∧ before.cuts = x.cuts
  packet : (mainBank s).reg 30 = pkt
  root : (mainBank s).reg 31 = .ptr r
  selection : ∀ i, selected s i ↔ relevant x lo a.pivot hi i
  readback : (∀ j, ∃ w, OwnerHeader x w ((mainBank s).reg (headerPort j))) ∧
    ∃ y, DirectRead x a lo hi y ∧ (detailBank s).reg = y.reg

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b low : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Store R_win 10}

theorem prepareAndClearOwnersRoutine_runs
    (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G low)
    (part : Split s.heap h f) (cur : (mainBank s).reg 0 = .ptr (u p))
    (root : (mainBank s).reg 9 = .ptr r) :
    ∃ t x a lo hi, prepareAndClearOwnersRoutine.Runs s t 878
      (C_core * volume I + f.keys.card + 12) ∧
      OwnerStage D r I K u cost b p ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨v,w,x,a,lo,hi,prep,keys,rep',ready,direct,origin⟩ :=
    prepareAndReadRoutine_runs rep edit part cur root
  obtain ⟨t,clear,out,pkt,ptr,hdr,save⟩ := clearOwnersRoutine_runs ready
  have run := Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) prep clear
  refine ⟨t,x,a,lo,hi,run.mono le_rfl (max_le (Nat.le_add_right ..)
    (Nat.add_le_add_right prep.output_size _)),⟨v,w,keys,rep',ready,direct,out⟩,origin,pkt,ptr,?_,
    ⟨fun j => ⟨_,by rw [hdr];exact ready.owners.headers j⟩,_,direct,save⟩⟩
  intro i
  obtain ⟨_,_,live,_⟩ := ready.layout
  obtain ⟨_,res,_⟩ := direct.affected
  unfold selected relevant
  simp_rw [hdr]
  rw [ready.owners.header_iff live.graph,← res.window]
  unfold windowResults hitBank rightStore
  rw [show (detailBank t).extra (R:=35) (K:=54) = (detailBank v).extra (R:=35) (K:=54)
    by unfold Store.extra;rw [save]]

end DCH.Unified.Merger.DisjointCoreWindow
