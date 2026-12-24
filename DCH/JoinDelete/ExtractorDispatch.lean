module

public import DCH.JoinDelete.ExtractorFunded
public import DCH.Merger.Machine.ScanPivotNativeZigStep
import Mathlib.Tactic

/-! Fetch the locator, side and directory through the installed slot. The nine extra steps are covered by the same reserve. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

theorem Fresh.dispatch {i : ℕ} {v : Local} {g₀ : Routine 10 9} (initial : Fresh D u.heap dir s I loc) (vis : p∈I.visible)
    (load : g₀.Runs u v 10 u.size) (heaps : v.heap=u.heap)
    (slot : v.reg 0=.ptr i) (entry : FingerTree.Code.read u.heap i 3=some (.ptr (loc.locate p)))
    (nil : v.reg 1=.nil) :
    ∃t ans next,Response (fun _ => Routine.seq 0 g₀ Zig.program) D dir u t s I loc true p [] ans next := by
  obtain ⟨legal,away,dis⟩ := initial.legal vis
  obtain ⟨ok,l,r,A,B,before⟩ := initial.paired
  obtain ⟨reg,es,ready,names⟩ := before.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp vis)))
  obtain ⟨skip,path⟩ := Zig.receipt ready legal away dis
  have packet : Packet D v.heap [] (v.reg 1) := ⟨[],nil,trivial,rfl,by simp⟩
  obtain ⟨t,g,go,out⟩ := Init.dispatch_runs (code:=Zig.algorithm)
    (cost:=457+37*0+351*(I.report (I.replace true p [])).length+300*skip.length) (show Stored D dir l r A B I loc.locate v.heap from heaps ▸ before) ready heaps slot
    (by rw [arg,heaps];exact entry) arg packet legal away
    (fun _ init arg root pkt => Zig.runs_with init arg root pkt legal away dis (by simp) path)
  have sz : v.size=u.size := by simp [Store.size,heaps]
  rw [sz] at go
  have joined := Routine.seq_runs 0 load go
  rw [max_eq_right (by omega : u.size≤u.size+2* ([] : List Point).length+(I.report (I.replace true p [])).length)] at joined
  refine ⟨t,response (alg:=fun _ => Routine.seq 0 g₀ Zig.program) ok legal joined
    (Init.Result_transport ready ready rfl heaps out) ?_⟩
  have first := initial.reserve
  have limit := path.limit
  have splice := count_splice p [] I.right
  unfold Handle.firstPass at first
  unfold editFee
  simp only [Inputs.replace,Inputs.write,Inputs.side,↓reduceIte,List.length_nil] at limit splice ⊢
  omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
