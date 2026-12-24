module

public import DCH.JoinDelete.ExtractorReply
import Mathlib.Tactic

/-! From the actual directory, exposed handle and input packet to the
new source threads and an ordered packet. The guard on the report is
the precondition for this specific tangent search. -/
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

theorem response {alg : Bool → Routine 10 9} {w : ℕ}
    (ok : layout s I loc) (legal : LegalReplace I d p L)
    (run : (alg d).Runs u t w (u.size+2*L.length+(news_).length))
    (out : Compact.Result D u t dir l r A B es I d p L loc.locate g)
    (clock : w≤s.reserve+editFee L.length (news_).length) :
    ∃ans next,Response alg D dir u t s I loc d p L ans next := by
  obtain ⟨C,E,resident,send,_⟩ := out.resident
  obtain ⟨a,e⟩ := rename ok legal (LocatorTable.injOn out.valid)
    (fun q vis _ => out.stable q (upperVertices_subset _ (mem_upperChain.mp vis)))
  have invoke : publicOps.replace s d (loc.locate p) L (charged L a) := ⟨a,e.runs,rfl⟩
  obtain ⟨_,_,_,_,work,peak⟩ := public_spec.replace_correct _ _ _ ok d p L legal _ invoke
  have length : a.output.length=(news_).length := by rw [e.output,List.length_map]
  change _≤_+_*(1+L.length+a.output.length) at work
  rw [length] at work
  refine ⟨charged L a,⟨g,impl.read a.state⟩,run.mono ?_ ?_,?_,covers (a:=a) ok e,invoke,⟨a,e,rfl⟩,
    ⟨e.ready,l,r,C,E,resident⟩,transferred e.ready send,e.output,e.decoded,e.kept,work,peak,
    public_spec.live _ _ _ e.ready⟩
  · obtain ⟨_,_,_,_,_,_,cost,_⟩ := e.source
    simp only [charged,length,cost];omega
  · simp only [charged,length];exact le_rfl
  · simp only [charged,length];exact out.size

theorem native_edit (ok : layout s I loc) (before : Stored D dir l r A B I loc.locate u.heap)
    (arg : u.reg 0=.ptr (loc.locate p)) (root : u.reg 9=.ptr dir)
    (packet : Packet D u.heap L (u.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive after_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (shape : p∉L → March.Allowed I after_ p L) :
    ∃t ans next,Reply D dir u t s I loc d p L ans next := by
  obtain ⟨t,es,g,run,_,out⟩ := March.runs before arg root packet legal away dis private_ shape
  exact ⟨t,response (alg:=March.algorithm) ok legal run out (by unfold editFee;omega)⟩

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
