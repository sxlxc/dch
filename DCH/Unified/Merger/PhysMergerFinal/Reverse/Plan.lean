module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Transfer
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode
open SplitterFast (fastSplitter)

variable {S T U : Finset Point} {H K : Finset Shortcut} {τ : Params}
  {raw : List (SiteBand S T H)} {es : List Entry} {l r : ℝ}
open ArchiveWindow

/-- Adjacent bands agree about temporary cuts. In reverse scan order a
pending right endpoint thus sees only cuts until its partner or the end. -/
def Aligned (raw : List (SiteBand S T H)) :=
  raw.IsChain fun x y => x.leftCut = y.rightCut

theorem aligned (tile : SiteBand.Tiling U l r raw) (roof : RoofSite S T U H l r) :
    Aligned raw.reverse := by
  apply List.isChain_reverse.mpr
  induction tile with
  | nil => simp
  | @cons b r bs sound width rest ih =>
    have more := ih (roof.restrict width.le le_rfl)
    cases bs with
    | nil => simp
    | cons c bs =>
      refine List.isChain_cons_cons.mpr ⟨?_,more⟩
      obtain ⟨ok,le,lt,hi⟩ := rest.restrictions c List.mem_cons_self
      have eq : b.hi = c.lo := by generalize b.hi = t at rest ⊢;cases rest;rfl
      have one := SiteBand.cut_sign roof b sound
        ⟨le_rfl,width.le.trans rest.span⟩ ⟨width.le,rest.span⟩ width.le
      have two := SiteBand.cut_sign roof c ok ⟨width.le.trans le,lt.le.trans hi⟩
        ⟨width.le.trans (le.trans lt.le),hi⟩ lt.le
      apply Bool.eq_iff_iff.mpr
      rw [two.1,one.2,eq]

theorem other (rep : Second.Repaired raw)
    (cuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (tab : CandidateTable T) : Nonempty (Opposite (K:=K) tab (interiorBands raw)) := by
  have gp := rep.geometry.gp
  rw [Finset.union_comm] at gp
  have back := RoofSite.on_domains gp rep.geometry.dis.symm cuts
    (fun x m => (rep.geometry.spans x m).symm)
  have ok := SiteBand.fuse_correct rep.tiling rep.geometry.roofSite
  obtain ⟨_,_,_,run,_⟩ := complete_inside_bands ok rep.geometry.roofSite back
    rep.geometry.cuts cuts rep.geometry.spans (sharpWindows _ _) tab
    (ColumnArray.build _ (upperChain_increasing T))
    (fun x _ => ColumnArray.valid_build _ x)
  exact run.opposite

abbrev cutEntries (zs : List SiteData) : List Entry := zs.map Entry.cuts

inductive Plan (τ : Params) : List (SiteBand S T H) → List Entry → Prop
  | nil : Plan τ [] []
  | ordinary {a b z p raw es} (tail : Plan τ raw es)
      (ok : Second.Plain τ (.ordinary (.normal a b) : SiteBand S T H) z) :
      Plan τ (.ordinary (.normal a b) :: raw) (.normal z p :: es)
  | cuts {a b z raw es} (tail : Plan τ raw es) :
      Plan τ (.reversed (.cut a) (.cut b) :: raw) (.cuts z :: es)
  | orphan {e b j cut raw es} (tail : Plan τ raw es) :
      Plan τ (.reversed (.equality e) (.cut b) :: raw) (.left j cut :: es)
  | whole {e f j raw es} (tail : Plan τ raw es)
      (lo : Faces τ false j.lo e) (hi : Faces τ true j.hi f) :
      Plan τ (.reversed (.equality e) (.equality f) :: raw) (.whole j :: es)
  | flush {a f i low hi spans zs} (len : List.length spans = List.length zs) :
      Plan τ (.reversed (.cut a) (.equality f) :: cutBands spans)
        (.right i low hi :: cutEntries zs)
  | join {a b i low hi f j cut e spans zs raw es} (tail : Plan τ raw es)
      (len : List.length spans = List.length zs)
      (left : Faces τ false j.lo e) (right : Faces τ true hi f) :
      Plan τ (.reversed (.cut a) (.equality f) :: (cutBands spans ++
        .reversed (.equality e) (.cut b) :: raw))
        (.right i low hi :: (cutEntries zs ++ .left j cut :: es))

private theorem pending {head : SiteBand S T H}
    (fits : List.Forall₂ (Fits τ) raw es)
    (adj : Aligned (head :: raw)) (cut : head.leftCut = true) :
    (∃ spans zs, raw = cutBands spans ∧ es = cutEntries zs ∧ spans.length = zs.length) ∨
    ∃ spans zs e b j d tail more,
      raw = cutBands spans ++ .reversed (.equality e) (.cut b) :: tail ∧
      es = cutEntries zs ++ .left j d :: more ∧ spans.length = zs.length ∧
      Faces τ false j.lo e ∧ Aligned tail ∧ List.Forall₂ (Fits τ) tail more := by
  induction fits generalizing head with
  | nil => exact .inl ⟨[],[],rfl,rfl,rfl⟩
  | @cons band row bs rest bind more ih =>
    obtain ⟨eq,next⟩ := List.isChain_cons_cons.mp adj
    rw [cut] at eq
    cases bind with
    | normal | right | whole => contradiction
    | @left e b j d face =>
      exact .inr ⟨[],[],e,b,j,d,bs,rest,rfl,rfl,rfl,face,next.tail,more⟩
    | @cuts a b z =>
      rcases ih next rfl with ⟨spans,zs,rfl,rfl,len⟩|⟨spans,zs,e,b',j,d,tl,ys,rfl,rfl,len,face,al,rel⟩
      · exact .inl ⟨(a,b)::spans,z::zs,rfl,rfl,congrArg Nat.succ len⟩
      exact .inr ⟨(a,b)::spans,z::zs,e,b',j,d,tl,ys,rfl,rfl,congrArg Nat.succ len,face,al,rel⟩

theorem plan (fits : List.Forall₂ (Fits τ) raw es) (adj : Aligned raw) : Plan τ raw es := by
  generalize n : raw.length = m
  induction m using Nat.strong_induction_on generalizing raw es with
  | h m ih =>
  cases fits with
  | nil => exact .nil
  | @cons band row bs rest bind more =>
    have tail := ih bs.length (by rw [List.length_cons] at n;omega) more adj.tail rfl
    cases bind with
    | normal ok => exact .ordinary tail ok
    | cuts => exact .cuts tail
    | left => exact .orphan tail
    | whole lo hi => exact .whole tail lo hi
    | right face =>
      rcases pending more adj rfl with ⟨spans,zs,rfl,rfl,len⟩|⟨spans,zs,e,b,j,d,tl,ys,rfl,rfl,len,l,al,rel⟩
      · exact .flush len
      exact .join (ih tl.length (by simp only [List.length_cons,List.length_append] at n;omega)
        rel al rfl) len l face

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
