module

public import DCH.JoinDelete.ExtractorStartup
import Mathlib.Tactic

/-! An exposed merger ready for either side's next edit on the shared
heap. Both the core result and the caller-owned packet have the actual
addresses allocated by the native Create. -/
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

open SharedHandle.Creation

theorem native_create (legal : I.Legal)
    (lhs : u.reg 0=head A) (rhs : u.reg 1=head B) (a : Chain u.heap 1 A) (b : Chain u.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (bases : BasesFrom D A B) :
    ∃t dir l r ans loc, Startup.Initialized D u t I dir l r A B ans loc := by
  obtain ⟨t,m,dir,l,r,es,out,go,created,time,peak,start⟩ :=
    Startup.receipt legal lhs rhs a b nd pa pb bases
  obtain ⟨v,call,order,work_,_,ok⟩ := Handle.realize Online.Search.specification legal start
    (Handle.distinct created.permanent.ready)
  let ans := published (I.left.length+I.right.length) v
  let tab : LocatorTable := ⟨locate es,impl.read v.state⟩
  have ran : publicOps.create I.left I.right ans := ⟨v,call,rfl⟩
  obtain ⟨_,_,_,work,space⟩ := public_spec.create_correct I legal ans ran
  have live := Init.Stored_copy created.merger created.extra
  have al : A.length=I.left.length := by simpa using congrArg List.length pa
  have bl : B.length=I.right.length := by simpa using congrArg List.length pb
  have read_ := (verified.locators _ _ _ ok).2
  refine ⟨t,dir,l,r,ans,tab,⟨m,es,out,created,rfl⟩,?time,go.mono ?_ le_rfl,?_,ran,live,⟨ok,l,r,A,B,live⟩,
    fun _ hi => created.permanent.private_ _ (List.mem_append_left _ hi),
    fun i row lk away => created.extra i row (created.permanent.frame i row lk away),created.root,
    transferred ok created.transfer,order,?_,work,space,public_spec.live _ _ _ ok⟩
  case time =>
    have tm := (start.bound legal).1
    simp only [ans,published,al,bl,order,List.length_map,creationFee]
    omega
  · rw [Init.clock_create,al,bl]
    exact le_max_of_le_right (by simp only [creationFee,order,List.length_map]; exact le_rfl)
  · simp only [ans,published,al,bl];omega
  · change v.output.map (impl.read v.state)=_
    rw [order,List.map_map]
    exact List.map_congr_left read_

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
