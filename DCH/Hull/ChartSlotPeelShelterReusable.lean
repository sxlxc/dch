module

public import DCH.Hull.ChartSlotPeelShelterEnabled
import Mathlib.Tactic

/-! From a packed visible removal to a second arbitrary removal on the same route, with a common space bound. -/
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

theorem entrySize (h : Prepared hs ranks d node owner frame X Y l s H m mate u K area last bs) :
    (Bind.window u K).size≤s.size+peak X bs := by
  have maxSize : (Bind.window u K).size≤u.size := by
    change K.keys.card≤(small u).heap.keys.card
    apply Finset.card_le_card
    intro z hz
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hz
    obtain ⟨r,lk,_⟩ := (h.start.data.heap.at_ _ _ rd).low
    have mem : z∈area.keys := Finmap.mem_of_lookup_eq_some lk
    rw [h.start.data.union,Finmap.keys_union]
    exact Finset.mem_union_left _ mem
  exact maxSize.trans h.run.output_size

theorem reusable_runs (tree : Mint.Tree hs ranks d H l node X)
    (third : Mint.Tree hs ranks d H r i B) (sep : Disjoint r.lines l.lines)
    (joined : 1<l.weight) (ok : Descent.Ready s H mate m frame)
    (closed : Lift.Closed H)

    (hx : x∈X) (pt : x.point=p)
    (arg : s.reg 0=.ptr (d.base p)) (slot_ : s.reg 2=.ptr x.addr)
    (live : (l.lines.erase p).Nonempty) (w : Word) :
    let z := ((BlockState.primary hs).erase l p).ret
    ∃t J n xs work A v F k next u K area last Y owner bs,
      roundPacket.Runs s t work (s.size+14*reports p xs+2*(packet l.lines p).length) ∧
      Shipment hs ranks d p H node x l.lines n s t J xs work ∧

      report.Runs s v (work+126*(packet l.lines p).length+203)
        (s.size+14*reports p xs+2*(packet l.lines p).length) ∧
      2^xs.length=l.weight ∧ z.lines=l.lines.erase p ∧ z.weight=l.weight ∧
      (∀y∈X,y.point≠p → y∈A) ∧
      Mint.Tree hs ranks d F z node A ∧ Mint.Tree hs ranks d F r i B ∧
      Check.Completed hs ranks d node i frame z r A B v F k next u K area last Y owner bs ∧
      Kept H m mate K area last ∧
      erase.Runs (retain s w) (retain u (t.reg 2))
        (fee l.lines p work A bs)
        (openSpace s l.lines p xs+peak A bs) ∧
      Held d K (packet l.lines p) ((retain u (t.reg 2)).reg 37) ∧
      leafPoints Y=vertexFinset z.lines ∧ Y.map Cell.point=UpperChain z.lines ∧
        ∃Z,∃hidden : Block rep,
          hidden.lines=left z.lines ∧ hidden.weight=z.weight ∧
          ∃n n' k x y ans out,
            Site.Wired d (Bind.window u K) owner node i (leafPoints Y) (left z.lines) r.lines
              (Y.length+Z.length) B.length (fun _ => []) n n' k x y ans out ∧
            ∃l' r' P Q,∃dst : ExtractorMove.Mem,
              Site.Attached d K (x.movedTo n'.heap) y n' l' r' z.lines r.lines P Q (fun _ => []) k ∧
              (Site.advertise.bank 4).Runs k dst (5*Q.length+9) k.size ∧
              Site.Lit k.heap dst.heap Q ∧ dst.size=k.size ∧
              dst.reg 0=head Q ∧ dst.reg 13=.ptr r' ∧ Merger.Physical.Chain dst.heap 1 Q ∧
              Q.map Cell.point=UpperChain (z.lines∪r.lines) ∧
              (∀y∈Q,y.base=d.base y.point) ∧

              let route : Site.Route :=
                ⟨d,z.lines∪r.lines,l',r',owner,left z.lines,r.lines,false,false⟩
              let cur : Site.Cursor :=
                ⟨K,x.movedTo dst.heap,y.movedTo dst.heap,slotsOf P Q,Y,
                  PointerMachine.Store.base (R:=12) (K:=4) dst,
                  fee l.lines p work A bs+Site.setupTime ans out P Q+1+(5*Q.length+9),
                  max (openSpace s l.lines p xs+peak A bs)
                    (Site.footprint (Bind.window u K) n k x y ans out)⟩
              Shelter.Controller hs ranks route (fun _ => true) cur hidden r node i Z B ∧
              route.store cur=z.lines∪r.lines ∧
              Family hs ranks ∅ d cur.mem.heap hidden node Z ∧ Family hs ranks ∅ d cur.mem.heap r i B ∧
              Held d cur.mem.heap (packet l.lines p) ((retain u (t.reg 2)).reg 37) ∧
              cur.work+(bs.map Bill.reserve).sum+cur.reserve+7000*remaining p xs+
                  13818*(packet l.lines p).length ≤
                prepaid l.lines xs+lightBudget A bs Z.length B.length+524 ∧

              cur.room≤room s l.lines p xs A bs Z.length B.length ∧
              ReadyFor hs ranks route cur hidden r node i Z B (z.lines∪r.lines)
                (vertexFinset z.lines)
                ((bs.map Bill.reserve).sum+7000*remaining p xs+13818*(packet l.lines p).length)
                (prepaid l.lines xs+lightBudget A bs Z.length B.length+524)
                (room s l.lines p xs A bs Z.length B.length) := by
  obtain ⟨t,J,n,xs,work,A,v,F,k,next,u,K,area,last,Y,owner,bs,
    run,delivery,first,depth,ids,weight,remains,post,untouched,done_,kept,all_,reply,
    pts,order,Z,hidden,lines,mass,n₁,n₂,k',lo,hi,ans,out,joined,l',r',P,Q,dst,attach,
    advert,change,sz,hd,root,chain,points,bases,active,set_,fresh,other_,hold,invoice,size⟩ :=
      routed_runs tree third sep joined ok closed hx pt arg slot_ live w
  refine ⟨t,J,n,xs,work,A,v,F,k,next,u,K,area,last,Y,owner,bs,
    run,delivery,first,depth,ids,weight,remains,post,untouched,done_,kept,all_,reply,
    pts,order,Z,hidden,lines,mass,n₁,n₂,k',lo,hi,ans,out,joined,l',r',P,Q,dst,attach,
    advert,change,sz,hd,root,chain,points,bases,active,set_,fresh,other_,hold,invoice,?_⟩
  obtain ⟨st,_,eq,_,pre,_,_,_⟩ := done_
  have len := pre.orders.2.2.2
  have under : (Bind.window u K).size≤openSpace s l.lines p xs+peak A bs :=
    (entrySize pre).trans (Nat.add_le_add_right (eq.le.trans first.output_size) _)
  let cur : Site.Cursor :=
    ⟨K,lo.movedTo dst.heap,hi.movedTo dst.heap,slotsOf P Q,Y,
      PointerMachine.Store.base (R:=12) (K:=4) dst,
      fee l.lines p work A bs+Site.setupTime ans out P Q+1+(5*Q.length+9),
      max (openSpace s l.lines p xs+peak A bs)
        (Site.footprint (Bind.window u K) n₁ k' lo hi ans out)⟩
  have fit := room_le (after:=dst) joined sz len under cur rfl rfl rfl size
  refine ⟨fit,enabled active set_ pts ?_ fit⟩
  exact le_trans (le_of_eq (by ac_rfl)) invoice
end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
