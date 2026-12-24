module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Stack
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Ordinary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine Decode ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}

abbrev BandAt (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) :=
  SiteBand (oldInner w τ) (edited w τ) (family w τ)

variable {raw bs acc : List (BandAt w τ)} {e r : EventAt w τ} {j : BandJob}

def Supply (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params)
    (tab : CandidateTable (edited w τ)) (raw : List (BandAt w τ)) :=
  ∀ e r, .reversed (.equality e) (.equality r) ∈ raw →
    ∃ block : Block w τ tab, block.a.point = e.point ∧ block.b.point = r.point

def Built (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params)
    (tab : CandidateTable (edited w τ)) (base h : Heap) (v : Word) (raw : List (BandAt w τ))
    (zs : List SiteData) :=
  ∃ f blocks pins,
    Stack (fun job seg => Rooted job f w.data (!b) τ seg) f
      (Second.Plain τ) h v raw zs (blocks : List (Block w τ tab)) pins ∧
    Region f base (zs.reverse.flatMap payloadRows ++ pins)

theorem keep_anchor {x : Data} {sd east : Bool} {d : BoundRec}
    (a : Anchor x sd f east d) (inc : Seed.Contains f g) : Anchor x sd g east d :=
  ⟨a.1,inc _ _ a.2.1,fun l m => ⟨inc _ _ (a.2.2 l m).1,(a.2.2 l m).2⟩⟩

theorem stationary_cuts (zs : List SiteData) :
    (cutEntries zs).filterMap Entry.stationary = [] := by
  induction zs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem joined {zs : List SiteData} (ctx : Context w τ) (inc : Seed.Contains w.ext base)
    (rows : ReverseBatch h v raw g m (some (e,r,j))) (body : Region f base (pinsFor j))
    (lo : Anchor w.data (!b) f false j.lo) (hi : Anchor w.data (!b) f true j.hi)
    (left : Faces τ false j.lo e) (right : Faces τ true j.hi r)
    (supply : Supply w τ tab (sweep (raw ++ bs) none acc))
    (tail : Supply w τ tab (sweep bs none (.reversed (.equality e) (.equality r) :: acc)) →
      Seed.Contains w.ext f → Built w τ tab f g m bs zs) :
    Built w τ tab base h v (raw ++ bs) zs := by
  rw [rows.pair_sweep] at supply
  obtain ⟨o,blocks,pins,stack,reg⟩ := tail supply (fun _ _ lk => body.keep _ _ (inc _ _ lk))
  obtain ⟨_,eq,_⟩ := stack.sweep_spec
  obtain ⟨block,low,high⟩ := supply e r (by rw [eq];exact List.mem_append_right _ List.mem_cons_self)
  have ready := ctx.pair (job:=j) (base:=o)
    (fun _ _ lk => reg.keep _ _ (body.keep _ _ (inc _ _ lk)))
    (keep_anchor lo reg.keep) (keep_anchor hi reg.keep) left right low high
  exact ⟨o,block::blocks,_,.pair stack rows ready
    (by rw [Seeding.columns,low,high]),
    by rw [←List.append_assoc];exact reg.compose body⟩

theorem build (ctx : Context w τ) (inc : Seed.Contains w.ext base)
    (sheet : Sheet w.data (!b) base h es)
    (supply : Supply w τ tab (sweep raw none acc)) (a : Plan τ raw es) :
    Built w τ tab base h (Reverse.cur es) raw (es.filterMap Entry.stationary) := by
  induction a generalizing h base acc with
  | nil =>
    have same := (identical h).unique_base sheet.rows
    subst h
    exact ⟨_,_,_,.nil,identical _⟩
  | @ordinary a b z p raw es _ model ih =>
    obtain ⟨g,f,rfl,fresh,next,body,live⟩ := sheet.peel
    obtain ⟨o,blocks,pins,stack,reg⟩ :=
      ih (fun _ _ lk => body.keep _ _ (inc _ _ lk)) next
        (acc:=.ordinary (.normal a b) :: acc) supply
    have part : Region f base (payloadRows z) := body
    rw [List.filterMap_cons,Entry.stationary]
    refine ⟨o,blocks,pins,.ordinary stack (Body.mono live reg.keep) model fresh,?_⟩
    apply (reg.compose part).perm
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  | @cuts a b z raw es _ ih =>
    obtain ⟨g,_,part,cuts,next⟩ := sheet.cuts
    obtain ⟨o,blocks,pins,stack,reg⟩ := ih inc next (acc:=acc) supply
    exact ⟨o,blocks,pins,.skip stack (.cuts part cuts),reg⟩
  | @orphan e b j d raw es _ ih =>
    obtain ⟨g,part,orphan,next⟩ := sheet.orphan
    obtain ⟨o,blocks,pins,stack,reg⟩ := ih inc next (acc:=acc) supply
    exact ⟨o,blocks,pins,.skip stack (.orphan part orphan),reg⟩
  | @whole e r j raw es _ left right ih =>
    obtain ⟨g,f,rfl,fresh,next,body,live⟩ := sheet.peel
    have ne : j.addr ≠ j.lo.addr := by
      intro eq
      apply fresh
      change j.addr ∈ g
      rw [eq]
      exact Finmap.mem_of_lookup_eq_some (next.rows.keep _ _ live.1.2.1)
    exact joined ctx inc (.whole fresh ne) body live.1 live.2 left right supply
      (fun su sub => ih sub next su)
  | @flush a r i low hi spans zs len =>
    have steps := sheet.flush
    rw [←len] at steps
    have batch := ReverseBatch.flush (a:=a) (e:=r) (xs:=spans) steps
    have end_ := Stack.skip
      (mode:=fun j (block : Block w τ tab) => Rooted j base w.data (!b) τ block)
      (rel:=Second.Plain τ) .nil batch
    rw [List.append_nil] at end_
    simp only [List.filterMap_cons,Entry.stationary,stationary_cuts]
    exact ⟨_,_,_,end_,identical _⟩
  | @join a b i low hi r j cut e spans zs raw es _ len left right ih =>
    obtain ⟨g,f,streak,next,body,lo,high⟩ := sheet.pair
    rw [←len] at streak
    have rows := ReverseBatch.join (a:=a) (b:=b) (e:=e) (f:=r) (xs:=spans) streak
    have eq : (.reversed (.cut a) (.equality r) :: (cutBands spans ++
        [.reversed (.equality e) (.cut b)]) : List (BandAt w τ)) ++ raw =
        .reversed (.cut a) (.equality r) :: (cutBands spans ++
        .reversed (.equality e) (.cut b) :: raw) := by simp
    rw [←eq] at supply ⊢
    simp only [List.filterMap_cons,Entry.stationary,List.filterMap_append,stationary_cuts,List.nil_append]
    exact joined ctx inc rows body lo high left right supply (fun su sub => ih sub next su)

theorem assemble_kept (ctx : Context w τ) (rep : Second.Repaired raw)
    (inc : Seed.Contains w.ext base) (sheet : Sheet w.data (!b) base h es)
    (fits : List.Forall₂ (Fits τ) raw.reverse es) (tab : CandidateTable (edited w τ)) :
    ∃ f zs blocks pins,
      Stack (fun job seg => Rooted job f w.data (!b) τ seg) f (Second.Plain τ)
        h (Reverse.cur es) raw.reverse zs (blocks : List (Block w τ tab)).reverse pins ∧
      Region f base (zs.reverse.flatMap payloadRows ++ pins) ∧ zs = es.filterMap Entry.stationary := by
  obtain ⟨sl⟩ := ctx.1
  obtain ⟨model⟩ := other rep (fun k mk => (sl.fr.rev k mk).shrink sl.fr.shrink Set.Subset.rfl) tab
  have supply : Supply w τ tab (sweep raw.reverse none []) := by
    have eq : sweep raw.reverse none [] = interiorBands raw := congrArg Prod.snd (scanBands_spec raw)
    rw [eq]
    intro e r m
    obtain ⟨a,b,first,last,⟨cells⟩⟩ := model.lookup e r m
    exact ⟨⟨a,b,cells⟩,first,last⟩
  obtain ⟨o,blocks,pins,stack,reg⟩ := build ctx inc sheet supply
    (plan fits (aligned rep.tiling rep.geometry.roofSite))
  exact ⟨o,_,blocks.reverse,pins,by rw [List.reverse_reverse];exact stack,reg,rfl⟩

theorem assemble (ctx : Context w τ) (rep : Second.Repaired raw)
    (inc : Seed.Contains w.ext base) (sheet : Sheet w.data (!b) base h es)
    (fits : List.Forall₂ (Fits τ) raw.reverse es) (tab : CandidateTable (edited w τ)) :
    ∃ f zs blocks pins,
      Stack (fun job seg => Rooted job f w.data (!b) τ seg) f (Second.Plain τ)
        h (Reverse.cur es) raw.reverse zs (blocks : List (Block w τ tab)).reverse pins ∧
      Region f base (zs.reverse.flatMap payloadRows ++ pins) := by
  obtain ⟨o,zs,blocks,pins,stack,reg,_⟩ := assemble_kept ctx rep inc sheet fits tab
  exact ⟨o,zs,blocks,pins,stack,reg⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
