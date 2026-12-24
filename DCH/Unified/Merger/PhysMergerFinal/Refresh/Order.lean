module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Provenance
import Mathlib.Tactic

/-! Pass from the execution history to a sequence of pending jobs, in
archive order. Retired rows stay in this proof as reversed pieces, but do
not appear in the physical queue. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

variable {hist : List (Bool × SiteData)} {tag : Bool} {view : SpliceView}
  {L : Finset Shortcut} {band : Former w τ}

private theorem tag_in (m : (tag,z) ∈ w.hist) : z ∈ stream tag w.hist :=
  List.mem_map.mpr ⟨(tag,z),List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩

private theorem forward (m : z ∈ stream false w.hist) (tagged : (tag,z) ∈ w.hist)
    (row : HistoricalRow τ view L band (tag,z)) :
    ∃ l r : End w τ, band = .ordinary (.normal l r) ∧
      z.lo.matches τ false l ∧ z.hi.matches τ true r := by
  cases tag
  · cases band with
    | ordinary b =>
      cases b with
      | normal l r => exact ⟨l,r,rfl,row.1,row.2.1⟩
      | inverted => exact row.elim
    | reversed a b => cases a <;> cases b <;> exact row.elim
  exact (separate w m (tag_in tagged)).elim

private theorem reverse (m : z ∈ stream true w.hist) (tagged : (tag,z) ∈ w.hist)
    (row : HistoricalRow τ view L band (tag,z)) :
    tag = true ∧ ∃ i j, band = .reversed (.equality i) (.equality j) := by
  cases tag
  · exact (separate w (tag_in tagged) m).elim
  cases band with
  | ordinary v => cases v <;> exact row.elim
  | reversed a b =>
    cases a <;> cases b
    all_goals first | exact ⟨rfl,_,_,rfl⟩ | exact row.elim

private theorem unpack {pre : List SiteData} {bands : List (Former w τ)}
    (sub : hist ⊆ w.hist) (order : hist.map Prod.snd = z::pre)
    (aligned : bands.Forall₂ (HistoricalRow τ view L) hist) :
    ∃ band rest tag tail, bands = band::rest ∧ (tag,z) ∈ w.hist ∧
      HistoricalRow τ view L band (tag,z) ∧ tail ⊆ w.hist ∧ tail.map Prod.snd = pre ∧
      rest.Forall₂ (HistoricalRow τ view L) tail := by
  cases aligned with
  | nil => contradiction
  | @cons band row rest tail hd tl =>
    obtain ⟨tag,y⟩ := row
    obtain ⟨rfl,eq⟩ := List.cons.inj order
    exact ⟨band,rest,tag,tail,rfl,sub List.mem_cons_self,hd,
      fun _ m => sub (List.mem_cons_of_mem _ m),eq,tl⟩

theorem ordered (trail : Trail a g' pre post) (g : Heap) (keys : Keys w) :
    ∀ᶠ τ in levels, ∀ (view : SpliceView) (L : Finset Shortcut),
      view.Valid (oldOuter w τ) (edited w τ) →
      GeneralPosition (oldInner w τ ∪ oldOuter w τ : Finset Point) →
      Disjoint (oldInner w τ) (oldOuter w τ) →
      upperClosure (edited w τ) ⊆ upperClosure (oldOuter w τ) →
      ∀ (hist : List (Bool × SiteData))
      (bands : List (Former w τ)), hist ⊆ w.hist → hist.map Prod.snd = pre →
      bands.Forall₂ (HistoricalRow τ view L) hist → (∀ band ∈ bands, Archived w τ band) →
      ∀ curr, post.Forall₂ (Next a g τ) curr → Provenance a g τ pre bands curr := by
  induction trail with
  | empty =>
    filter_upwards with τ
    intro view L valid gp dis shrink hist bands sub order aligned cert curr edits
    have eq : hist = [] := by simpa using order
    subst hist
    cases aligned
    cases edits
    exact ⟨[],rfl,.nil,.nil⟩
  | @reverse z old new mem own pay trail ih =>
    filter_upwards [ih,Fixed.side_triples I J K G b] with τ tail triples
    intro view L valid gp dis shrink hist bands sub order aligned cert curr edits
    obtain ⟨band,rest,tag,rows,rfl,tagged,hd,sub',order',tl⟩ := unpack sub order aligned
    obtain ⟨rfl,i,j,rfl⟩ := reverse mem tagged hd
    cases edits with
    | @cons _ x _ next edit more =>
      have head := reverse_piece mem own edit (i:=i) (j:=j) hd valid gp dis triples shrink (cert _ List.mem_cons_self)
      have end_ := tail view L valid gp dis shrink rows rest sub' order' tl (fun _ m => cert _ (.tail _ m)) next more
      exact Provenance.cons (left:=[x]) head end_
  | @forward z o old new mem fate pay stable trail ih =>
    have canonical (y) (m : y ∈ o) := (stable y m).2.2 (keys z mem)
    filter_upwards [ih,fate.pack g mem pay canonical] with τ tail head
    intro view L valid gp dis shrink hist bands sub order aligned cert curr edits
    obtain ⟨band,rest,tag,rows,rfl,tagged,hd,sub',order',tl⟩ := unpack sub order aligned
    obtain ⟨l,r,rfl,low,high⟩ := forward mem tagged hd
    obtain ⟨left,right,rfl,one,two⟩ := split_next edits
    exact Provenance.cons (head l r low high left one)
      (tail view L valid gp dis shrink rows rest sub' order' tl (fun _ m => cert _ (.tail _ m)) right two)

theorem _root_.DCH.Unified.Merger.PhysMergerFinal.Start.Launch.Trail.packed
    (trail : Trail a g' w.sites post) (g : Heap) (keys : Keys w) :
    ∀ᶠ τ in levels, ∀ ctx : Stage2Input τ (frontSource w.post),
      OpenOrder ctx.toEngineInput w.v w.y w.hist w.m w.gone →
      ∀ curr, post.Forall₂ (Next a g τ) curr →
        Provenance a g τ w.sites ctx.w.faces.part.live.bands curr := by
  filter_upwards [ordered trail g keys] with τ step
  intro ctx al
  exact step _ _ ctx.fr.edit ctx.fr.oldGP ctx.fr.oldDis ctx.fr.shrink w.hist ctx.w.faces.part.live.bands (fun _ m => m) rfl al.aligned (archived ctx)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
