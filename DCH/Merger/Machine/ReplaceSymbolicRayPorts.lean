module

public import DCH.Merger.Machine.ReplaceSymbolicSnapshot
import Mathlib.Tactic

/-! At a directed end ray reload the physical finger, neighboring shell and opposite tip. Route the two addresses and the bypass headers into the FindBridge registers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference
open BridgeCode.RequestHeap (World)
open FiniteQueue (Ticket)
open scoped Classical

variable {I Y : Inputs} {p : Point} {W : World} {C : RepairBatch.Context} {e : ExecutedSearch}
  {a : Args} {v : BridgeCode.Mem} {h k t : Storage}

namespace Native

def rayCode (i : Ray) : Code := .seq (probeRay i.1 i.2) (RayScan.arrange i.1 i.2)

theorem ray_load {dir : ℕ} (ready_ : W.Ready v) (all_ : Complete Y W)
    (port : v.reg 38=.ptr dir) (cache : RayScan.Directory v.heap dir W.xs)
    (g left : Bool) (x y tip : Cell) (end_ : tipOf (W.xs (!g)) left=some tip)
    (hit : found (W.xs g) tip=some (x,y)) :
    Load v v (rayCode (g,left)) (some ⟨RayScan.direction g left,(first x tip left).addr,
      (last y tip left).addr⟩) (rayCode (g,left)).cost := by
  obtain ⟨u,get,heap,cur,tip_,save⟩ := peek_exec g left v W.xs W.roots dir ready_.threads
    (ready_.headers _) port cache ready_.nul
  have data : ∀ c∈tipOf (W.xs (!g)) left,HasPayload u.heap c := by
    intro c m
    apply heap ▸ Chain.hasPayload (ready_.threads _).cells
    cases left
    · exact List.mem_of_mem_getLast? m
    · exact List.mem_of_mem_head? m
  obtain ⟨b,test,ht,answer,keep⟩ := cached_probe_exec u left (W.xs g) (tipOf (W.xs (!g)) left)
    (oriented_sort (all_ g) true) (fun c m => heap ▸ Chain.hasPayload (ready_.threads g).cells m)
    data cur tip_ ((save 5 (by decide)).trans ready_.nul) ((save 19 (by decide)).trans ready_.zero)
  have stage : (probeRay g left).exec v=some b := by
    simp only [probeRay,Script.exec,get,Option.bind_some,test]
  have ans : (tipOf (W.xs (!g)) left).bind (found (W.xs g))=some (x,y) := by rw [end_];exact hit
  obtain ⟨pa,pb⟩ := answer.2 x y ans
  have tp : b.reg 36=.ptr tip.addr := by
    simpa [end_,word] using (keep 36 (by unfold probeSafe compareSafe triSafe;decide)).trans tip_
  obtain ⟨z,route,hz,l,r,sources,banks⟩ := arrange_exec b g left x y tip pa pb tp
  have hdr (i : Bool) : b.reg (header i)=v.reg (header i) :=
    (keep _ (by unfold probeSafe compareSafe triSafe;cases i <;> decide)).trans
      (save _ (by cases i <;> decide))
  have bank (i f : Bool) : b.reg (headReg i f)=v.reg (headReg i f) :=
    (keep _ (by unfold probeSafe compareSafe triSafe;cases i <;> cases f <;> decide)).trans
      (save _ (by cases i <;> cases f <;> decide))
  refine .run ?_ ⟨hz.trans (ht.trans heap),l,r,fun i => (sources i).trans (hdr _),
    fun i f => (banks i f).trans (bank _ _)⟩
  simp only [rayCode,Script.exec,stage,Option.bind_some,route]

private theorem ray_bound (i : Ray) (f : Fin 9) : (rayCode i).cost≤serviceToll i f := by
  rw [rayCode,Script.cost,serviceToll,RayScan.searchOverhead]
  omega

private theorem ray_one {i : Ray} {now : Ray→Option RayRow} {dir : ℕ}
    (ready_ : C.toWorld.Ready v) (all_ : Complete Y C.toWorld) (dis : exclusive Y)
    (port : v.reg 38=.ptr dir) (cache : RayScan.Directory v.heap dir C.xs)
    (result : RayScan.Result C I Y p i now h k (some e))
    (supplied : Supplied Y C.toWorld e a) :
    Load v v (rayCode i) (some a) (rayCode i).cost := by
  cases sel : scheduledRow I Y p i now with
  | none =>
    rw [RayScan.Result,sel] at result
    cases result.2
  | some row =>
    rw [RayScan.Result,sel] at result
    obtain ⟨x,y,tip,end_,hit,_,_,update,init⟩ := result
    obtain ⟨_,ran,eq⟩ := init e rfl
    rw [←eq] at update
    obtain ⟨l,r,left,right,out,inc,_⟩ := update.slots
    have both := (bracket_sound _ _ (Option.filter_eq_some_iff.mp hit).1).1.members
    rcases i with ⟨g,west⟩
    have tipMem : tip∈C.xs (!g) := by
      cases west;exact List.mem_of_mem_getLast? end_;exact List.mem_of_mem_head? end_
    have mx : first x tip west∈C.xs (RayScan.direction g west) := by
      cases west;exact tipMem;exact both.1
    have my : last y tip west∈C.xs (!RayScan.direction g west) := by
      cases west
      · simpa only [RayScan.direction,Bool.false_eq_true,ite_false,Bool.not_not,last] using both.2
      · exact tipMem
    rw [same all_ dis supplied ran mx my left right out inc]
    exact ray_load ready_ all_ port cache g west x y tip end_ hit

inductive Rays (v : Mem) : List Ray → List (Option Args) → ℕ → Prop where
  | done : Rays v [] [] 0
  | cons {i : Ray} {a : Option Args} {is : List Ray} {ps : List (Option Args)} {j k : ℕ}
      (take : Load v v (rayCode i) a j) (tail : Rays v is ps k) :
      Rays v (i::is) (a::ps) (j+k)

theorem rays {now : Ray→Option RayRow} {dir : ℕ} {is : List Ray} {rs : List (Option ExecutedSearch)}
    {ps : List (Option Args)} (ready_ : C.toWorld.Ready v) (all_ : Complete Y C.toWorld)
    (dis : exclusive Y) (port : v.reg 38=.ptr dir) (cache : RayScan.Directory v.heap dir C.xs)
    (history : Results C I Y p now h k is rs) (ports : List.Forall₂ (Fits Y C.toWorld) rs ps) :
    ∃n,Rays v is ps n ∧ n≤passToll C.link is := by
  induction history generalizing ps with
  | nil =>
    cases ports
    exact ⟨0,.done,le_rfl⟩
  | @cons h k t i job is jobs result _ ih =>
    cases ports with
    | @cons _ arg _ ps fit rest =>
      obtain ⟨n,tail,price⟩ := ih rest
      rw [passToll]
      cases job with
      | none =>
        cases arg with
        | none => exact ⟨_,.cons .skip tail,Nat.add_le_add (Nat.zero_le _) price⟩
        | some => contradiction
      | some e =>
        cases arg with
        | none => contradiction
        | some a =>
          have start := ray_one ready_ all_ dis port cache result fit
          have := ray_bound i C.link
          exact ⟨_,.cons start tail,Nat.add_le_add (by omega) price⟩

end Native

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search
