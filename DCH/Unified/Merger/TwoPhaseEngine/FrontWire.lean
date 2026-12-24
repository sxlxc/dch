module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontWireBank
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPatch
import Mathlib.Tactic

/-! Physical entry to the mixed sweep. The saved ports in the front hold
locator addresses. Field five of each locator reaches its actual search
node, including the case of a virtual endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open PerturbCmp PhysMergerStep Historical Overlay Filter MergerBands
open scoped Classical

namespace FrontWire
abbrev F := 140 + R_win + 124
abbrev N := R_win + R_tp + R_tp
abbrev M := R_win + R_tp

theorem Load.update {m n : ℕ} {s : Store m 10}
    {src : Fin n → Source m} {target : Fin n → Word}
    (ok : Load s src target) (i : Fin n) {x : Source m} {w : Word}
    (gives : x.Gives s w) : Load s (Function.update src i x) (Function.update target i w) := by
  intro j
  by_cases eq : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
    exact gives
  rw [Function.update_of_ne eq,Function.update_of_ne eq]
  exact ok j

def routeSrc (i : Fin R_win) : Source F :=
  if i = win 1 then .copy (SpineFront.arg 1) else .clear

def phaseSrc (j : Fin R_tp) : Source F :=
  if h : j.val < R_win then .copy (Fin.castAdd 124 (SpineFront.scratch ⟨j.val,h⟩)) else .clear

def stateSrc :=
  Function.update (Function.update phaseSrc (slot (arg 9)) .clear)
    (port 1) (.copy (SpineFront.arg 1))

def patchSrc :=
  Function.update (Function.update stateSrc (port 31) (.read (SpineFront.arg 126) 5))
    (port 30) (.read (SpineFront.arg 127) 5)

def sources : Fin N → Source F := pair (pair routeSrc stateSrc) patchSrc

def scratchSrc : Fin M → Source F :=
  pair (fun _ : Fin R_win => .clear) (fun _ : Fin R_tp => .clear)

theorem route (t : SpineFront.FrontMem) : Load t routeSrc (frontRoute t).reg := by
  intro i
  by_cases eq : i = win 1 <;> simp [routeSrc,frontRoute,eq,Source.Gives]

theorem phase (t : SpineFront.FrontMem) : Load t phaseSrc (SpineFront.phase t).reg := by
  intro j
  unfold phaseSrc SpineFront.phase SearchBounds.phaseView
  dsimp only
  split <;> rfl

theorem state (t : SpineFront.FrontMem) : Load t stateSrc (frontState t).reg := by
  exact ((phase t).update (slot (arg 9)) (x:=.clear) (w:=.nil) rfl).update
    (port 1) (x:=.copy (SpineFront.arg 1)) (w:=t.reg (SpineFront.arg 1)) rfl

def scratch := (Banks.store (fun _ : Fin R_win => .nil) (fun _ : Fin R_tp => .nil) ∅).reg

theorem clearBank (t : SpineFront.FrontMem) (n : ℕ) :
    Load t (fun _ : Fin n => .clear) (fun _ => .nil) := fun _ => rfl

theorem blank (t : SpineFront.FrontMem) : Load t scratchSrc scratch :=
  (clearBank t R_win).pair (clearBank t R_tp) ∅

end FrontWire

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post

theorem frontPatch_ends (legal : J.Legal) :
    (frontSource post).patch.west = lo ∧ (frontSource post).patch.east = hi := by
  obtain ⟨τ,model,pad⟩ := (post.model.exact.and (TieBookWrapper.padded legal G)).exists
  have nd : ((data.lane b).map Loc.point).Nodup := by
    apply List.Nodup.of_map (TaggedPoint.eval τ)
    rw [List.map_map]
    change ((data.lane b).map (Loc.eval τ)).Nodup
    rw [(model b).2.1,pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  let patch := (frontSource post).patch
  change patch.west = lo ∧ patch.east = hi
  obtain ⟨_,_,_,span⟩ := post.model.span
  have cut : data.lane b = patch.pre ++ patch.west :: (patch.fresh ++ patch.east :: patch.post) :=
    patch.cut
  exact ⟨List.inj_on_of_nodup_map nd (by simp [cut]) (by simp [span]) patch.low,
    List.inj_on_of_nodup_map nd (by simp [cut]) (by simp [span]) patch.high⟩

open FrontWire

theorem FrontWire.loaded (legal : J.Legal)
    (west : t.reg (SpineFront.arg 126) = .ptr lo.addr)
    (east : t.reg (SpineFront.arg 127) = .ptr hi.addr) :
    Load t sources (frontSweep t (frontSource post).patch.west (frontSource post).patch.east).reg := by
  obtain ⟨wl,er⟩ := frontPatch_ends post legal
  rw [wl,er]
  have node {v : Loc} (m : v ∈ data.lane b) (i : Fin 140)
      (ptr : t.reg (SpineFront.arg i) = .ptr v.addr) :
      (Source.read (SpineFront.arg i) 5).Gives t (.ptr v.node) := by
    obtain ⟨_,rd,_,_,field⟩ := post.nodes _ _ m
    have view : Split (ext ∪ f) ext f := ⟨rfl,post.disjoint⟩
    exact ⟨_,_,ptr,ColumnRay.included post.split.eq post.split.sep _ _ (view.read rd),field⟩
  obtain ⟨_,_,_,span⟩ := post.model.span
  have left := node (v:=lo) (by simp [span]) 126 west
  have right := node (v:=hi) (by simp [span]) 127 east
  exact ((route t).pair (state t) t.heap).pair
    (((state t).update (port 31) left).update (port 30) right) t.heap

def frontWire := FrontWire.fill sources
def frontWireScratch := FrontWire.fill (pair sources scratchSrc)

theorem frontWire_runs (legal : J.Legal)
    (west : t.reg (SpineFront.arg 126) = .ptr lo.addr)
    (east : t.reg (SpineFront.arg 127) = .ptr hi.addr) (regs : Fin N → Word) :
    frontWire.Runs (t.extend regs)
      (t.extend (frontSweep t (frontSource post).patch.west (frontSource post).patch.east).reg)
      (2*N) t.size :=
  fill_runs (loaded post legal west east) regs

/-- The extra bank initializes all scratch registers for the reverse pass. -/
theorem frontWireScratch_runs (legal : J.Legal)
    (west : t.reg (SpineFront.arg 126) = .ptr lo.addr)
    (east : t.reg (SpineFront.arg 127) = .ptr hi.addr) (regs : Fin (N+M) → Word) :
    frontWireScratch.Runs (t.extend regs)
      (t.extend (Banks.store (frontSweep t (frontSource post).patch.west
        (frontSource post).patch.east).reg FrontWire.scratch t.heap).reg)
      (2*(N+M)) t.size :=
  fill_runs ((loaded post legal west east).pair (blank t) t.heap) regs

/-- Run the supplied sweep on the initialized bank, leaving the saved
front registers available for the subsequent repair. -/
def afterFrontWire (P : SweepCode) : Routine (F+N) 10 :=
  .seq (Fin.castAdd N (SpineFront.arg 19)) frontWire (RegisterMap.program P (Banks.right F N))

theorem afterFrontWire_runs (legal : J.Legal)
    (west : t.reg (SpineFront.arg 126) = .ptr lo.addr)
    (east : t.reg (SpineFront.arg 127) = .ptr hi.addr) (regs : Fin N → Word)
    {P : SweepCode} {out : SweepState} {k cap : ℕ}
    (run : P.Runs (frontSweep t (frontSource post).patch.west (frontSource post).patch.east) out k cap) :
    (afterFrontWire P).Runs (t.extend regs) (Banks.store t.reg out.reg out.heap) (2*N+1+k) cap := by
  have prefixRun := frontWire_runs post legal west east regs
  have main := Banks.right_runs (a:=t.reg) (b:=(frontSweep t (frontSource post).patch.west
    (frontSource post).patch.east).reg) (h:=t.heap) run
  exact (Routine.seq_runs (Fin.castAdd N (SpineFront.arg 19)) prefixRun main).mono
    le_rfl (max_le run.input_size le_rfl)

end DCH.Unified.Merger.TwoPhaseEngine
