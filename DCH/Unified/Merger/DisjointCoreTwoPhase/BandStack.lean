module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandTape
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PlanPublication
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DropCuts
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Mixed
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandFold
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open scoped Classical

variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks : List (HeldSegment S D tab)}


/-- Stack of paused ordinary cells and reversed bands. Each temporary
fragment has its own disjoint heap. No joined splitter witness is needed. -/
inductive BandStack (mode : BandJob → HeldSegment S D tab → Prop) (f : Heap) (rel : SiteBand S T H → SiteData → Prop) :
    Heap → Word → List (SiteBand S T H) → List SiteData → List (HeldSegment S D tab) → ℕ → Prop
  | nil : BandStack mode f rel f .nil [] [] [] 0
  | ordinary {h w bs zs blocks n a b p z}
      (tail : BandStack mode f rel h w bs zs blocks n) (cell : Payload f z)
      (model : rel (.ordinary (.normal a b)) z) (fresh : z.addr ∉ h) :
      BandStack mode f rel (h.insert z.addr (siteRow z p w)) (.ptr z.addr)
        (.ordinary (.normal a b) :: bs) (z::zs) blocks n
  | cuts {g d h w bs zs blocks n l r p z}
      (tail : BandStack mode f rel h w bs zs blocks n) (part : Split g d h) (rows : Cuts d z p w) :
      BandStack mode f rel g (.ptr z.addr) (.reversed (.cut l) (.cut r) :: bs) zs blocks (d.keys.card+n)

  | pair {h w bs zs blocks n j block} {e f' : EdgeEquality S T H}
      (tail : BandStack mode f rel h w bs zs blocks n)
      (ready : mode j block) (fresh : j.addr ∉ h)
      (ends : Seeding.columns block = (e.point.1,f'.point.1)) :
      BandStack mode f rel (h.insert j.addr (j.raw w)) (.ptr j.addr)
        (.reversed (.equality e) (.equality f') :: bs) zs (block::blocks) n

variable {mode : BandJob → HeldSegment S D tab → Prop} {f g h : Heap} {rel : SiteBand S T H → SiteData → Prop} {w : Word} {bs : List (SiteBand S T H)}
    {zs : List SiteData} {n : ℕ}

theorem BandStack.contains (stack : BandStack mode f rel h w bs zs blocks n) : Seed.Contains f h := by
  induction stack with
  | nil => exact fun _ _ lk => lk
  | ordinary _ _ _ fresh ih => exact fun _ _ lk => Divide.include_insert fresh _ _ _ (ih _ _ lk)
  | pair _ _ fresh _ ih => exact fun _ _ lk => Divide.include_insert fresh _ _ _ (ih _ _ lk)
  | cuts _ part _ ih => exact fun _ _ lk => (swapSplit part).read (ih _ _ lk)

theorem BandStack.insert (stack : BandStack mode f rel h w bs zs blocks n) {i : ℕ}
    (fresh : i ∉ h) (r : TieBookWrapper.Row) :
    BandStack mode (f.insert i r) rel (h.insert i r) w bs zs blocks n := by
  have inc : Seed.Contains f (f.insert i r) := Divide.include_insert (fun m => by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact fresh (Finmap.mem_of_lookup_eq_some (stack.contains _ _ lk))) _
  induction stack with
  | nil => exact .nil
  | ordinary _ data model off ih =>
    rw [Finmap.mem_insert,not_or] at fresh
    rw [Finmap.insert_insert_of_ne _ (Ne.symm fresh.1)]
    exact .ordinary (ih fresh.2) ⟨data.low.mono inc,data.high.mono inc,
      fun _ _ lk => inc _ _ (data.sub _ _ lk),data.closed,data.tree⟩ model
      (fun m => (Finmap.mem_insert.mp m).elim (Ne.symm fresh.1) off)
  | pair _ data off ends ih =>
    rw [Finmap.mem_insert,not_or] at fresh
    rw [Finmap.insert_insert_of_ne _ (Ne.symm fresh.1)]
    exact .pair (ih fresh.2) data
      (fun m => (Finmap.mem_insert.mp m).elim (Ne.symm fresh.1) off) ends
  | cuts _ part rows ih =>
    obtain ⟨a,b⟩ := part.fresh fresh
    exact .cuts (ih b) (swapSplit ((swapSplit part).insert a r)) rows

private theorem snoc {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    {a : α} {b : β} (h : xs.Forall₂ R ys) (p : R a b) :
    (xs ++ [a]).Forall₂ R (ys ++ [b]) := by
  induction h with
  | nil => exact .cons p .nil
  | cons h _ ih => exact .cons h ih

private theorem append_visible (x : SiteBand S T H)
    (step : pushBand x (none,[]) = (none,[x])) (bs : List (SiteBand S T H)) :
    ArchiveWindow.interiorBands (bs.reverse ++ [x]) =
      ArchiveWindow.interiorBands bs.reverse ++ [x] := by
  have conv (xs : List (SiteBand S T H)) : ArchiveWindow.interiorBands xs = (scanBands xs.reverse).2 :=
    (congrArg Prod.snd (scanBands_spec xs)).symm
  rw [conv,conv,List.reverse_append,List.reverse_reverse]
  simp only [scanBands,List.reverse_singleton,List.singleton_append,List.foldl_cons,step]
  suffices ∀ (acc : Option (EdgeEquality S T H) × List (SiteBand S T H)),
      (bs.foldl (fun a b => pushBand b a) (acc.1,acc.2 ++ [x])).2 =
      (bs.foldl (fun a b => pushBand b a) acc).2 ++ [x] from this (none,[])
  induction bs with
  | nil => intro acc;rfl
  | cons y ys step =>
    intro acc
    rw [List.foldl_cons,List.foldl_cons]
    have carry : pushBand y (acc.1,acc.2 ++ [x]) =
        ((pushBand y acc).1,(pushBand y acc).2 ++ [x]) := by
      unfold pushBand
      split <;> try rfl
      cases acc with | mk opt _ => cases opt <;> rfl
    rw [carry]
    exact step _

open ArchiveWindow

theorem BandStack.models (stack : BandStack mode f rel h w bs zs blocks n) :
    ((interiorBands bs.reverse).filter isForward).Forall₂ rel zs.reverse ∧
    blocks.reverse.map Seeding.columns = (interiorBands bs.reverse).filterMap reverseColumns := by
  induction stack with
  | nil => exact ⟨.nil,rfl⟩
  | @ordinary _ _ bs _ _ _ a b _ _ _ _ model _ ih =>
    rw [List.reverse_cons,append_visible _ rfl bs,List.filter_append,List.filterMap_append,
      List.reverse_cons]
    exact ⟨snoc ih.1 model,by rw [ih.2];simp [reverseColumns]⟩
  | @pair _ _ bs _ _ _ j block e f' _ _ _ ends ih =>
    rw [List.reverse_cons,append_visible _ rfl bs,List.filter_append,List.filterMap_append,
      List.reverse_cons,List.map_append,List.map_singleton,ends,ih.2]
    exact ⟨by simpa [isForward] using ih.1,rfl⟩
  | @cuts _ _ _ _ bs _ _ _ l r _ _ _ _ _ ih =>
    rw [List.reverse_cons,erase_cuts bs.reverse [] l r,List.append_nil]
    exact ih

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
