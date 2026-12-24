module

public import DCH.Merger.Machine.ReplaceSymbolicCoverage

import Mathlib.Tactic

/-! The same two threaded sources and bounded directories service every request. Build the proof of the search layout at the supplied pointers without an input traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}

open Tie (Field Kind Payload)
variable {M : ℕ}

namespace Search
open BridgeCode (Rules classifier)
variable {D E : Finset Payload} {a b : Payload}

open FingerTree.Code SourceSplice
open BridgeCode (Position Directory Arc targetCell firstArc clipped selected)
variable {q : Cell} {h : Storage}

variable {m : Heap} {arcs : List Arc} {i n : ℕ}

variable {U : Finset Point} {chain : SearchChain U} {side f : Bool} {jumps : Bypasses}
  {t : BridgeCode.Tape chain side} {tbl : BridgeCode.Tables t jumps} {w : Window}

variable {e : ExecutedSearch} {P : BridgeCode.Layout e} {st : SearchPosition}
local notation "inRange_" => SearchPosition.Valid st (SearchChain.length (ExecutedSearch.A e)) (SearchChain.length (ExecutedSearch.B e)) (ExecutedSearch.gi e) (ExecutedSearch.gj e)
local notation "l_" => BridgeCode.Tape.cell (BridgeCode.Layout.l P) (Window.atIndex (SearchPosition.left (ExecutedSearch.start e)))
local notation "r_" => BridgeCode.Tape.cell (BridgeCode.Layout.r P) (Window.atIndex (SearchPosition.right (ExecutedSearch.start e)))
local notation "left_" => SearchChain.node (ExecutedSearch.A e) (Window.atIndex (SearchPosition.left st))
local notation "right_" => SearchChain.node (ExecutedSearch.B e) (Window.atIndex (SearchPosition.right st))
local notation "which_" => Merger.direction left_ right_ (ExecutedSearch.z e)

variable {v : BridgeCode.Mem}


open BridgeCode (Reg Saved SavedRows headReg savedArcs savedLookups Origin FromEvent Launched
  FacingRow fullTables face_contiguous facing_row rawSound chainL chainR searchCost)
open BridgeCode.RequestHeap (World commit commit_frame)
variable {W : World} {x y : Point} {bank : Bool → List BridgeCode.Saved} {rev : Bool}
  {xs ys : List Cell} {es : List BridgeCode.Saved}

local notation "ls_" => List.toFinset (Inputs.side Y rev)
local notation "rs_" => List.toFinset (Inputs.side Y (!rev))
local notation "headL_" => RequestHeap.World.xs W rev
local notation "headR_" => RequestHeap.World.xs W (!rev)
local notation "tabL_" => RequestHeap.World.bank W rev
local notation "tabR_" => RequestHeap.World.bank W (!rev)
local notation "origin_" => Origin e ls_ rs_ x y (savedLookups ls_ rs_ x y tabL_ tabR_)
variable {l r : Cell}

variable {args : Args}


structure Bound (W : World) (v : BridgeCode.Mem) (s : Setting) (D : Finset Payload)
    (args : Args) (P : BridgeCode.Layout e) : Prop where
  rows : P.Rows v.heap
  left : Available D s P.lt
  right : Available D s P.rt
  ports : P.Event ⟨wire v.reg args,v.heap⟩
  lmem : ∀i,i<e.A.length → P.l.cell i∈W.xs args.rev
  rmem : ∀i,i<e.B.length → P.r.cell i∈W.xs (!args.rev)

theorem arrange (ready : W.Ready v) (all_ : Complete Y W) (sub : Y.points⊆D.image (point s))
    (supplied : Supplied Y W e args) : e.U∪e.V⊆Y.points ∧
      ∃P : BridgeCode.Layout e,Bound W v s D args P := by
  obtain ⟨a,ma,b,mb,ea,eb,origin⟩ := supplied.pair
  refine ⟨cuts origin,?_⟩
  obtain ⟨p,rfl⟩ := origin.plan
  let rev := args.rev
  let j := savedLookups (Y.side rev).toFinset (Y.side (!rev)).toFinset a.point b.point (W.bank rev) (W.bank (!rev))
  let u := p.execution j
  obtain ⟨pre,post,ax⟩ := List.append_of_mem ma
  obtain ⟨back,front,bx⟩ := List.append_of_mem mb
  obtain ⟨X,xa,xh,fullX⟩ := facing_row (q:=a) (pre:=pre) (post:=post)
    (ax ▸ ready.threads rev) (ax ▸ all_ rev) false
  obtain ⟨Z,zb,zh,fullZ⟩ := facing_row (q:=b) (pre:=back) (post:=front)
    (bx ▸ ready.threads (!rev)) (bx ▸ all_ (!rev)) true
  have xf : X.xs++X.extra=W.xs rev := fullX.trans ax.symm
  have zf : Z.extra++Z.xs=W.xs (!rev) := fullZ.trans bx.symm
  have ld := ready.banks rev
  have rd := ready.banks (!rev)
  let lt := fullTables X.tape j (X.xs++X.extra) (face_contiguous X (xf ▸ all_ rev))
    (W.bank rev) ld.fits (xf ▸ ld.live) ld.sep rfl
  let rt := fullTables Z.tape j (Z.extra++Z.xs) (face_contiguous Z (zf ▸ all_ (!rev)))
    (W.bank (!rev)) rd.fits (zf ▸ rd.live) rd.sep rfl
  let P : BridgeCode.Layout u := ⟨X.tape,Z.tape,lt,rt⟩
  obtain ⟨vl,lc,lg,lenL⟩ := X.data
  obtain ⟨vr,rc,rg,lenR⟩ := Z.data
  have llen : u.A.length=X.xs.length := lenL
  have rlen : u.B.length=Z.xs.length := lenR
  have lm (i) (hi : i<u.A.length) : P.l.cell i∈W.xs rev := by
    change X.tape.cell i∈_
    rw [lc,atCell_eq (llen ▸ hi),←xf]
    exact List.mem_append_left _ (List.getElem_mem ..)
  have rm (i) (hi : i<u.B.length) : P.r.cell i∈W.xs (!rev) := by
    change Z.tape.cell i∈_
    rw [rc,atCell_eq (rlen ▸ hi),←zf]
    exact List.mem_append_right _ (List.getElem_mem ..)
  have faceL : (P.l.cell u.start.left.atIndex).addr=X.base := by
    change (X.tape.cell (u.A.length-1)).addr=_;rw [lc,llen];exact X.tip
  have faceR : (P.r.cell u.start.right.atIndex).addr=Z.base := by
    change (Z.tape.cell 0).addr=_;rw [rc];exact Z.tip
  have lp := (P.l.position (u.valid.1.2.trans_le u.valid.2.2.1)).trans origin.leftTip
  have rp := (P.r.position (u.valid.2.2.2.1.2.trans_le u.valid.2.2.2.2.2)).trans origin.rightTip
  refine ⟨P,⟨⟨vl,vr,ld.rows,rd.rows⟩,available_of sub all_ ld.live lm (fun _ => rfl),
    available_of sub all_ rd.live rm (fun _ => rfl),?_,lm,rm⟩⟩
  change P.Event _
  refine ⟨?_,?_,faceL ▸ lg,faceR ▸ rg,rfl,rfl,⟨X.root,?_,?_⟩,⟨Z.root,?_,?_⟩,?_,?_,?_⟩
  · exact congrArg Word.ptr (faceL.trans (xa.trans ea)).symm
  · exact congrArg Word.ptr (faceR.trans (zb.trans eb)).symm
  · exact (ready.headers rev).trans (congrArg Word.ptr xh.symm)
  · change FingerTree.Code.read _ _ 1=some (.ptr (X.tape.cell 0).addr)
    rw [lc];exact X.first
  · exact (ready.headers (!rev)).trans (congrArg Word.ptr zh.symm)
  · change FingerTree.Code.read _ _ 8=some (.ptr (Z.tape.cell (u.B.length-1)).addr)
    rw [rc,rlen];exact Z.last
  · rw [lp,rp]
    change 2*((a.point.1+b.point.1)/2)=_
    ring
  · intro f;cases f <;> exact ld.heads _
  · intro f;cases f <;> exact rd.heads _

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
