module

public import DCH.Parametric.RankJournal
public import DCH.Kinetic.EpochOperations

/-! Carry operations run directly on primary block handles. The full-rank
walk is shared with the production of the carry journal, so the group
mergers run once. The cursor bypasses every unaffected suffix of ranks. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger Tournament Cslib.Algorithms.Lean
open scoped Classical

structure Read {σ} (rep : σ → Inputs → LocatorTable → Prop) (h : ℕ) where
  selection : Plan (Route h)
  result : Carried rep

def readJournal {σ ops rep φ C h} (hs : Spec (σ := σ) ops rep φ C) (g lev : ℕ)
    (c : Cache (Block rep) h) (x : Block rep) : Buckets (Route h) → Read rep h
  | [] => ⟨⟨[],0,[],[]⟩,x,[],1⟩
  | b::bs =>
    if b.length+1 < g then ⟨⟨[],0,b,bs⟩,x,[],b.length+2⟩ else
      let src := x::b.map c.get
      let j := group (primary hs) src
      let old := streams src
      let new_ := envelopeStream j.ret
      let tail := readJournal hs g (lev+1) c j.ret bs
      let p := tail.selection
      ⟨⟨b++p.retired,p.levels+1,p.first,p.tail⟩,tail.result.final,
        ⟨lev+1,src,old.ret,j.ret,new_.ret⟩::tail.result.steps,
        j.time+tail.result.work+old.time+new_.time+(h+4)*b.length+4⟩

theorem readJournal_ok {σ ops rep φ C h} (hs : Spec (σ := σ) ops rep φ C) (g lev : ℕ)
    (c : Cache (Block rep) h) (x : Block rep) (bs : Buckets (Route h)) :
    let out := readJournal hs g lev c x bs
    let spec := journal hs g lev x (rankData c.get bs)
    out.selection = plan g bs ∧ out.result.final = spec.final ∧ out.result.steps = spec.steps ∧
      out.result.work = spec.work + (h+2)*out.selection.retired.length := by
  induction bs generalizing lev x with
  | nil => simp [readJournal,journal,plan,rankData]
  | cons b bs ih =>
    simp only [readJournal,journal,plan,rankData,List.map_cons,List.length_map]
    split
    · simp
    · let z := (group (primary hs) (x::b.map c.get)).ret
      obtain ⟨hp,he,hs',hc⟩ := ih (lev+1) z
      dsimp [z,rankData] at hp he hs' hc
      simp only [List.length_append,Nat.mul_add]
      refine ⟨by rw [hp],he,congrArg (List.cons _) hs',?_⟩
      rw [hc]; ring

structure Head {σ} (rep : σ → Inputs → LocatorTable → Prop) (h : ℕ) where
  ranks : Buckets (Route h)
  free : List (Route h)
  blocks : Cache (Block rep) h
  directory : Directory h

def Head.project {σ rep H D j t} {A : Instance H D} (s : EpochState (Block (σ := σ) rep) H A j t) :
    Head rep (epochHeight j) := ⟨s.layer.ranks,s.layer.free,s.layer.blocks,s.directory⟩

structure Insertion {σ} (rep : σ → Inputs → LocatorTable → Prop) (h : ℕ) where
  head : Head rep h
  address : Address
  births : List (Birth rep)

def Head.insert {σ ops rep φ C h} (hs : Spec (σ := σ) ops rep φ C) (g : ℕ) (s : Head rep h) (a : Point) :
    TimeM ℕ (Option (Insertion rep h)) :=
  let P := primary hs
  let leaf := P.singleton a
  let run := readJournal hs g 0 s.blocks leaf.ret s.ranks
  let p := run.selection
  match p.retired++s.free with
  | [] => ⟨none,leaf.time+run.result.work+p.retired.length+1⟩
  | r::avail =>
    let b := Layer.putBlock P s.blocks p.retired r run.result.final
    let owners := s.directory.install p.retired r a
    ⟨some ⟨⟨p.finish r,avail,b.ret,owners.ret⟩,s.directory.fresh,run.result.steps⟩,
      leaf.time+run.result.work+b.time+owners.time+p.retired.length+p.levels+4⟩

end DCH.Parametric.Outer
