module

public import DCH.Hull.ChartSlotPeelShelterSession
import Mathlib.Tactic

/-! Initialize a nonempty extractor directly at a fresh join and retain an actual cursor for arbitrary later deletions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}


open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}

open Arena (clearedRows clearedRows_lookup clearedRows_keys)
open Merger.Physical.SharedHandle (base_copy)
variable {front back : Site}

namespace Answer

def Activated (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node i owner : ℕ) (l r : Block rep)
    (X Y B : List Cell) (u : Machine) (K : Rows 9) (bs : List Bill) (fee₀ limit : ℕ) :=
  leafPoints Y=vertexFinset l.lines ∧ Y.map Cell.point=UpperChain l.lines ∧
        ∃Z,∃hidden : Block rep,
          hidden.lines=left l.lines ∧ hidden.weight=l.weight ∧
          ∃n n' k x y ans out,
            Site.Wired d (Bind.window u K) owner node i (leafPoints Y) (left l.lines) r.lines
              (Y.length+Z.length) B.length (fun _ => []) n n' k x y ans out ∧
            ∃l' r' P Q,∃dst : ExtractorMove.Mem,
              Site.Attached d K (x.movedTo n'.heap) y n' l' r' l.lines r.lines P Q (fun _ => []) k ∧
              (Site.advertise.bank 4).Runs k dst (5*Q.length+9) k.size ∧
              Site.Lit k.heap dst.heap Q ∧ dst.size=k.size ∧
              dst.reg 0=head Q ∧ dst.reg 13=.ptr r' ∧ Merger.Physical.Chain dst.heap 1 Q ∧
              Q.map Cell.point=UpperChain (l.lines∪r.lines) ∧
              (∀y∈Q,y.base=d.base y.point) ∧

              let route : Site.Route :=
                ⟨d,l.lines∪r.lines,l',r',owner,left l.lines,r.lines,false,false⟩
              let cur : Site.Cursor :=
                ⟨K,x.movedTo dst.heap,y.movedTo dst.heap,slotsOf P Q,Y,
                  PointerMachine.Store.base (R:=12) (K:=4) dst,
                  fee₀+time X bs+22+Site.setupTime ans out P Q+1+(5*Q.length+9),
                  max (limit+peak X bs)
                    (Site.footprint (Bind.window u K) n k x y ans out)⟩
              Shelter.Controller hs ranks route (fun _ => true) cur hidden r node i Z B ∧
              route.store cur=l.lines∪r.lines ∧
              Family hs ranks ∅ d cur.mem.heap hidden node Z ∧ Family hs ranks ∅ d cur.mem.heap r i B ∧
              cur.work+(bs.map Bill.reserve).sum+cur.reserve≤fee₀+lightBudget X bs Z.length B.length+22 ∧
              cur.room≤limit+peak X bs+Site.capacityRate Books.rate*(1+(X.length+Z.length)+B.length) ∧
              Histories hs ranks route cur hidden r node i Z B (l.lines∪r.lines)
                (vertexFinset l.lines) (bs.map Bill.reserve).sum
                (fee₀+lightBudget X bs Z.length B.length+22)
                (limit+peak X bs+Site.capacityRate Books.rate*(1+(X.length+Z.length)+B.length))


theorem activate (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs)
    (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B)
    (sep : Disjoint r.lines l.lines)
    (ready : Route hs ranks d owner node i l r Y B (Bind.window u K) (fun _ => []))
    (fee₀ limit : ℕ) (bound : s.size≤limit) :
    Activated hs ranks d node i owner l r X Y B u K bs fee₀ limit := by
  obtain ⟨pts,order,Z,hidden,lines,_,rest,_,n₁,n₂,k',lo,hi,ans,out,joined,l',r',P,Q,dst,attach,
    advert,change,sz,hd,root,chain,points,bases,signs,_,_,_,invoice,size⟩ :=
    light h tree third ready (ps:=[]) (w:=.nil) ⟨[],rfl,trivial,rfl,rfl,by simp⟩
  obtain ⟨base,flags⟩ := before_attach h tree third
  obtain ⟨G,X',low,lhs,mass,primary,side,off⟩ :=
    shelter h tree.family third.family sep attach change (attach.flags base _ flags).2.2 lo
  have count : X'.length=Z.length := by
    have same := primary.current.hull.points.trans
      (show UpperChain low.lines=Z.map Cell.point by rw [rest.current.hull.points,lhs,lines])
    simpa using congrArg List.length same
  rw [←count] at joined invoice size
  let route : Site.Route := ⟨d,l.lines∪r.lines,l',r',owner,left l.lines,r.lines,false,false⟩
  let cur : Site.Cursor :=
    ⟨K,lo.movedTo dst.heap,hi.movedTo dst.heap,slotsOf P Q,Y,
      PointerMachine.Store.base (R:=12) (K:=4) dst,
      fee₀+time X bs+22+Site.setupTime ans out P Q+1+(5*Q.length+9),
      max (limit+peak X bs) (Site.footprint (Bind.window u K) n₁ k' lo hi ans out)⟩
  have active : Shelter.Controller hs ranks route (fun _ => true) cur low r node i X' B :=
    ⟨⟨signs,rfl⟩,⟨lhs,rfl,G,primary,side,off⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨_,_,_,_,_,_,split_,_⟩ := h.phases
  have set_ : route.store cur=l.lines∪r.lines :=
    congrArg (fun v => v∪r.lines) split_.sets.2.2
  have under : (Bind.window u K).size≤limit+peak X bs :=
    (entrySize h).trans (Nat.add_le_add_right bound _)
  have len := h.orders.2.2.2
  have narrow : cur.peak≤limit+peak X bs+(Site.startCap Books.rate+4)*(1+(X.length+X'.length)+B.length) := by
    unfold capacity at size
    exact max_le (Nat.le_add_right ..)
      (((le_max_right ..).trans size).trans (Nat.add_le_add_right (Nat.add_le_add_right bound _) _))
  have fit := room_le (after:=dst) joined sz len under cur rfl rfl rfl narrow
  have total : cur.work+(bs.map Bill.reserve).sum+cur.reserve≤
      fee₀+lightBudget X bs X'.length B.length+22 := by
    change fee₀+time X bs+22+Site.setupTime ans out P Q+1+(5*Q.length+9)+(bs.map Bill.reserve).sum+
      Site.equity (lo.movedTo dst.heap) (hi.movedTo dst.heap)≤_
    omega
  exact ⟨pts,order,X',low,lhs,mass,n₁,n₂,k',lo,hi,ans,out,joined,l',r',P,Q,dst,attach,
    advert,change,sz,hd,root,chain,points,bases,active,set_,off.keeps.tree primary,off.keeps.tree side,
    total,fit,histories active set_ pts total fit⟩

end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
