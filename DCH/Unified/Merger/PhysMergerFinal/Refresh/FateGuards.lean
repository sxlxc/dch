module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Guard
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Target
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Live
public import DCH.Merger.RetractedColors
import Mathlib.Tactic

/-! Pull each guard back through a change to its facing exit. The two
ends can have different original types after an equality is installed. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}
open Launch (oldInner oldOuter edited family End firstX lastX Trimmed Scanned)

variable {k : ℕ} {r : State} {x : SiteData}

open SplitterFast (fastSplitter)
variable {S V T : Finset Point} {H L : Finset Shortcut} {i j : SiteEnd S V L}
  {rows : List (SiteInput S)} {mid : SiteData}

open Launch (StampedAt)
variable {a : Enclosed w t} {g : Heap} {old : Option Point}

/-- Changing the stored contact of a ray preserves the physical splitter. -/
structure SameSplitter (y x : SiteData) : Prop where
  inner : x.inner = y.inner
  keys : x.keys = y.keys
  handle : x.handle = y.handle
  phi : x.splitterPhi = y.splitterPhi
  storage : x.storage = y.storage
  closed : x.closed = y.closed

theorem SameSplitter.checked (ok : Fixed.Checked w y back x) : SameSplitter y x := by
  rcases ok with ⟨_,rfl⟩|⟨_,_,_,⟨rfl,_⟩|⟨_,_,_,_,rfl⟩⟩ <;>
    cases back <;> constructor <;> rfl

theorem SameSplitter.trans (one : SameSplitter z y) (two : SameSplitter y x) : SameSplitter z x :=
  ⟨two.inner.trans one.inner,two.keys.trans one.keys,two.handle.trans one.handle,
    two.phi.trans one.phi,two.storage.trans one.storage,two.closed.trans one.closed⟩

def shadow (back : Bool) (p : Option Point) (d : SiteInput S) :=
  if back then siteBlue p d else siteRed p d

def Recedes (w : Work root I J K G u b flip p xs h f src out)
    (τ : Params) (x : SiteData) (back : Bool) (old : Option Point) :=
  ∀ d : Current w τ, (boundary x back).matches τ back d →
    ∀ row : SiteInput (oldInner w τ),
      shadow back (if back then d.blueExit else d.redExit) row → shadow back old row

theorem Next.noColor (ed : Next a g τ y x) (pol : y.polarity = !b)
    (kind : (boundary y back).kind = .equality) : Recedes w τ x back old := by
  intro d md row
  rw [ed.fixed pol back kind] at md
  cases d with
  | selected => exact Kind.noConfusion (kind.symm.trans md.1)
  | equality => cases back <;> simp [shadow,SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue]

theorem Next.recedes (ed : Next a g τ y x) (pol : y.polarity = !b)
    (shrink : upperClosure (edited w τ) ⊆ upperClosure (oldOuter w τ))
    {i : End w τ} (match_ : (boundary y back).matches τ back i) :
    Recedes w τ x back (if back then i.blueExit else i.redExit) := by
  cases i with
  | equality => exact ed.noColor pol match_.1
  | selected c =>
    obtain ⟨d,md,point⟩ := ed.selected pol back match_.1 _ match_
    intro q mq row
    rw [←Stamp.same_exit md mq]
    cases d with
    | equality => cases back <;> simp [shadow,SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue]
    | selected now =>
      have tests := replacement_shrinks_tests c now point.symm
        (clippedRegion_mono shrink (family w τ)) row.ray
      cases back
      · simpa [shadow,SiteEnd.redExit,siteRed] using tests.1
      simpa [shadow,SiteEnd.blueExit,siteBlue] using tests.2

def Tested (τ : Params) (S : Finset Point) (z : SiteData) (red blue : Option Point) :=
  z.closed = true → Opening.Retained z → ∃ c,
    fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage ∧
    ∀ rows : List (SiteInput S), rows.map SiteInput.p = z.inner.map (Loc.eval τ) →
      Stamp.GuardTests rows red blue c

theorem SameSplitter.tests {red blue : Option Point} (same : SameSplitter y x)
    (tests : Tested τ S y red blue) : Tested τ S x red blue := by
  unfold Tested Opening.Retained PacketSite.Suspended SiteData.entries at *
  rw [same.closed,same.handle,same.keys,same.inner,same.phi,same.storage]
  exact tests

theorem Tested.guards {red blue : Option Point} (tests : Tested τ (oldInner w τ) y red blue)
    (same : SameSplitter y x) (lo : Recedes w τ x false red) (hi : Recedes w τ x true blue)
    (cl : x.closed = true) : Stamp.Guards τ (oldInner w τ) (edited w τ) (family w τ) x := by
  intro joined
  obtain ⟨c,rep,ok⟩ := same.tests tests cl joined
  refine ⟨c,rep,?_⟩
  intro l r low high rows pts
  obtain ⟨left,right⟩ := ok rows pts
  exact ⟨fun i h eq hit => left i h eq (lo l low _ hit),
    fun i h eq hit => right i h eq (hi r high _ hit)⟩

theorem InstalledBoth.kinds (done : InstalledBoth w z y x s r n k)
    (mem : z ∈ stream false w.hist) : x.lo.kind = .equality ∧ x.hi.kind = .equality := by
  obtain ⟨_,ready,_,_,_,_,_,_,order,_⟩ := (done.current.and w.ordered).exists
  obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
  obtain ⟨_,_,_,_,_,left,_,_,_,_,_,_,_,_,right,_⟩ := ready i j lo hi
  exact ⟨left.1,right.1⟩

theorem Tested.empty {g' : Heap} (pay : StampedAt a g' y) :
    Tested τ (oldInner w τ) y none none := by
  intro cl _
  obtain ⟨c,tree⟩ := pay.closed cl
  exact ⟨c,tree,fun _ _ => by simp [Stamp.GuardTests,siteRed,siteBlue]⟩

theorem Fate.guards {g' : Heap} (fate : Fate w z (some y))
    (mem : z ∈ stream false w.hist) (pay : StampedAt a g' y)
    (initial : Stamp.GuardedArchive w.x I K) (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ g x, Next a g τ y x → SameSplitter y x → x.closed = true →
      Stamp.Guards τ (oldInner w τ) (edited w τ) (family w τ) x := by
  have pol := polarity pay
  filter_upwards [prior_guards initial edit,w.ordered] with τ old data
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨i,j,state,_,_,_,lo,hi,rows,points,_⟩ :=
    Cursor.stationary_archive ctx.w.faces.part.live order.aligned mem
  intro g x ed same
  cases fate with
  | same =>
    have tested : Tested τ (oldInner w τ) z i.redExit j.blueExit := by
      intro cl joined
      obtain ⟨c,tree,tests⟩ := old z mem cl _ _ joined
      exact ⟨c,tree,tests i j lo hi⟩
    exact tested.guards same (ed.recedes pol ctx.fr.shrink lo)
      (ed.recedes pol ctx.fr.shrink hi)
  | @single _ back _ _ _ _ done proof =>
    obtain ⟨mid,l,q,col,len,eq⟩ := proof
    have kept := done.other
    have tests : Tested τ (oldInner w τ) mid (if back then i.redExit else none)
        (if back then none else j.blueExit) :=
      col.guards (fun cl => old z mem cl _ _) lo hi (a.stationary mem).length len
        points.symm rows.ordered
    subst y
    have keepTree : SameSplitter mid (update mid back l q) := by cases back <;> constructor <;> rfl
    have transfer := keepTree.trans same
    cases back
    · change (update mid false l q).hi = z.hi at kept
      rw [←kept] at hi
      exact tests.guards transfer (ed.noColor pol rfl) (ed.recedes pol ctx.fr.shrink hi)
    change (update mid true l q).lo = z.lo at kept
    rw [←kept] at lo
    exact tests.guards transfer (ed.recedes pol ctx.fr.shrink lo) (ed.noColor pol rfl)
  | both _ _ done =>
    obtain ⟨left,right⟩ := done.kinds mem
    exact (Tested.empty pay).guards same (ed.noColor pol left) (ed.noColor pol right)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
