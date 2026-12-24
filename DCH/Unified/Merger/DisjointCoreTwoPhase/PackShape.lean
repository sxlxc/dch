module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Splitter (values Packet firstPtr lastPtr)
open SplitterFast (Layout JoinedRep joinedPhi)
open DCH.Unified.JoinDelete
namespace Fusion

structure ReverseSpan where
  lo : BoundRec
  hi : BoundRec
  first : Word
  stop : Word
  startL : Word
  startR : Word
  vs : List Loc

def ReverseSpan.job (r : ReverseSpan) (z : SiteData) (x y : Fragment) (mid : List Item) : Job :=
  ⟨x,y,mid,z.lo,z.hi,r.lo,r.hi,r.first,r.stop,r.startL,r.startR,r.vs,z.inner,z.keys⟩

variable {v : Splitter.ClosedTree.Regs} {xs mid ys : List Item} {p q : ℕ}
    {a b h : Heap} {z : SiteData} {r : ReverseSpan}

theorem joined_credit (phi : z.splitterPhi = joinedPhi p q xs.length mid.length ys.length)
    (items : values (xs ++ mid ++ ys) = z.entries) :
    walkReserve (values xs) p + walkReserve (values ys) q ≤ siteReserve z := by
  have len : xs.length + ys.length ≤ z.inner.length := by
    have eq := congrArg List.length items
    simp only [values,List.length_map,List.length_append,SiteData.entries,List.length_zip] at eq
    omega
  have pay : fastSplitter.openPhi (values xs) p + fastSplitter.openPhi (values ys) q ≤
      z.splitterPhi := by
    change SplitterFast.openPhi _ _ + SplitterFast.openPhi _ _ ≤ _
    simp only [phi,SplitterFast.openPhi,values,List.length_map,joinedPhi,SplitterFast.savedBlocks,
      Nat.mul_add]
    omega
  have fee := Nat.mul_le_mul_left rate_sp pay
  have size := Nat.mul_le_mul_left I_walk len
  simp only [walkReserve,siteReserve,values,List.length_map,Nat.mul_add] at fee size ⊢
  omega

theorem joined_parts (layout : Layout v xs mid ys p q a b h)
    (phi : z.splitterPhi = joinedPhi p q xs.length mid.length ys.length)
    (items : values (xs ++ mid ++ ys) = z.entries)
    (ord : (z.entries.map Prod.fst).Pairwise (· < ·))
    (len : z.keys.length = z.inner.length) (sorted : (Candidate.keys r.vs).Pairwise (· < ·)) :
    ∃ x y, let j := r.job z x y mid
      PackedFields j v ∧ j.Valid ∧ j.credit ≤ siteReserve z ∧
      ∃ g, Packet ∅ mid g ∧ Split h j.parts g := by
  let x : Fragment := ⟨v 0,v 24,v 25,values xs,p,a⟩
  let y : Fragment := ⟨v 7,v 8,v 9,values ys,q,b⟩
  have left : Rep (v 0) (v 24) (v 25) (values xs) p a := by
    rw [layout.left,layout.right]
    simpa [FingerTree24SplitJoin.endWord,firstPtr,lastPtr,values,FingerTree24SplitJoin.entries]
      using (SplitterIO.model layout.root).toRep
  have right : Rep (v 7) (v 8) (v 9) (values ys) q b := by
    rw [layout.side.left,layout.side.right]
    simpa [FingerTree24SplitJoin.endWord,firstPtr,lastPtr,values,FingerTree24SplitJoin.entries]
      using (SplitterIO.model layout.side.shape).toRep
  have eq : (r.job z x y mid).items = z.entries := by
    rw [← items]
    change values xs ++ values mid ++ values ys = _
    simp only [values,List.map_append]
  have pkt : Packet ((a ∪ b) ∪ (∅ : Heap)) mid h := by simpa using layout.pkt
  obtain ⟨g,pk,d,hp⟩ := Splitter.Full.peel pkt (rows_disjoint_comm (TieBookWrapper.emptySep _))
  refine ⟨x,y,⟨rfl,rfl,rfl,rfl,rfl,rfl,layout.cur⟩,
    ⟨left,right,layout.dis,?_,sorted,eq.symm,len⟩,joined_credit phi items,g,pk,hp,d⟩
  rwa [eq]

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
