module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactExchange
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}

variable {job : BandJob} {S T : Finset Point} {H K : Finset Shortcut}
  {e d : EdgeEquality S T H} {x : Data} {sd : Bool} {tab : CandidateTable T}
  {raw : List (SiteBand S T H)} {zs : List SiteData} {blocks : List (HeldSegment S K tab)}
  {rel : SiteBand S T H → SiteData → Prop} {mode : BandJob → HeldSegment S K tab → Prop}
  {block : HeldSegment S K tab}

theorem extendPin (live : PinnedLane x f sd) (inc : Seed.Contains f g) : PinnedLane x g sd := by
  refine ⟨?_,?_,?_,live.owner⟩
  · intro pre v tail eq
    obtain ⟨_,rd,more⟩ := live.links pre v tail eq
    exact ⟨_,inc _ _ rd,more⟩
  · intro v m
    obtain ⟨_,lk,rest⟩ := live.caches _ m
    exact ⟨_,inc _ _ lk,rest⟩
  intro d c m
  obtain ⟨⟨l,r⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := live.pins d c m
  exact ⟨⟨inc _ _ l,inc _ _ r⟩,a,b,br,⟨u,v,inc _ _ lu,inc _ _ lv,ua,vb⟩,
    row,inc _ _ lk,fields⟩

variable {loc : Point → Loc} {lo hi : ℝ} {l z : State}

theorem Batch.stack (batch : Batch x sd h τ e d l z s t events)
    (stack : CoalescingStack (fun j b => Second.Pinned.Ready j f x sd τ b) f rel
      s.heap (saved s (arg 3)) raw zs blocks)
    (input : Input x sd h τ S T H loc) (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T (discretize T H) H lo hi)
    (left : e.point.1 ∈ Set.Icc lo hi) (right : d.point.1 ∈ Set.Icc lo hi)
    (first : block.a.point = e.point) (last : block.b.point = d.point)
    (lane : SpineFront.LaneRows h (!sd) (x.lane (!sd))) (inc : Seed.Contains h f)
    (order : ∀ vs : List Loc, vs.Sublist (x.lane (!sd)) →
      vs.map (Loc.eval τ) = closedPart (UpperChain T) block.a.point.1 block.b.point.1 →
      (Candidate.keys vs).Pairwise (· < ·)) :
    ∃ base, Seed.Contains f base ∧
      CoalescingStack (fun j b => Second.Pinned.Ready j base x sd τ b) base rel
        t.heap (saved t (arg 3)) (.reversed (.equality e) (.equality d)::raw) zs (block::blocks) := by
  obtain ⟨q,r,job,g,push,_,one,two⟩ := batch.push
  have ends : Seeding.columns block = (e.point.1,d.point.1) := by
    change (block.a.point.1,block.b.point.1) = _
    rw [first,last]
  have ready (base) (sub : Seed.Contains f base) (rows : PairRows base q r job) :
      Second.Pinned.Ready job base x sd τ block := by
    have keep : Seed.Contains h base := fun _ _ lk => sub _ _ (inc _ _ lk)
    refine rows.ready one two input cuts roof left right first last ?_ ?_ ?_ order
    · intro side
      by_cases eq : side = sd
      · subst side;exact extendPin input.lane.pin keep
      rw [show side = (!sd) by cases side <;> cases sd <;> first | rfl | contradiction]
      exact extendPin input.other.pin keep
    · intro v m
      exact ((nodes lane m).mono keep).2
    intro v m
    obtain ⟨_,rd,_,_,_,ptr⟩ := input.lane.cache _ m
    exact ⟨_,keep _ _ rd,ptr⟩
  obtain ⟨base,sub,_,result⟩ := push.stack stack ready ends
  exact ⟨base,sub,result⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
