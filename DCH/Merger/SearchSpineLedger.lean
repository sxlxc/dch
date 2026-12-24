module

public import DCH.Merger.SearchSpinePublish
import Mathlib.Tactic

/-! Identify both streams produced by the link splice. Every entry
in the retirement stream was removed by this very drain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing Links ReverseJobs
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}

theorem drain_once {u w : Store}
    (run : Drain g l r' u xs n) (other : Drain g l r' w ys t) : xs=ys := by
  induction run generalizing w ys t with
  | stop =>
    cases other with
    | stop => rfl
    | step more => exact (more rfl).elim
  | step more read_ _ ih =>
    cases other with
    | stop => exact (more rfl).elim
    | step _ read' tail =>
      cases Option.some.inj (read_.symm.trans read')
      exact congrArg (_::·) (ih tail)

theorem spent_once {u : Store}
    (run : Links.Run g l r' xs h ys n) (other : Links.Run g l r' xs u zs t) : ys=zs := by
  obtain ⟨_,_,a,_⟩ := run
  obtain ⟨_,_,b,_⟩ := other
  exact drain_once a b

def Streams (g : Store) (l r : Ref) (left right : Bool) (front back fresh : Tape)
    (h : Store) (spent : Tape) (work : ℕ) :=
  let f := fingers g l r left right
  ∃mergeTime t,
    Merge (packet front).ret (packet back).ret fresh mergeTime ∧
    Links.Run g f.ret.1 f.ret.2 fresh h spent t ∧
    work=f.time+(packet front).time+(packet back).time+mergeTime+t+6

def Ledger (patch : ArchivePatch part ss written) (v : SpliceView)
    (prior : Opposite (K:=K) source hist.bands)
    (back : ColumnArray (UpperChain T)) (tab : CandidateTable T)
    (read : GuardAccess) (fetch : ReadCross) (blocks : List (HeldSegment S K tab))
    (src : PacketStream PhaseRef) (fee : ℕ)
    (g : Store) (ll rr : Ref) (fresh : Tape) (h : Store) (spent emitted : Tape) (time : ℕ) :=
  let tips := boundaryPackets fetch i₀.point j₀.point src.bands
  ∃core ticks estimate work,
    CoreCall K S tab fetch back src core ticks ∧
    Output v read i₀.point j₀.point prior.blocks tips.ret.1 tips.ret.2 core blocks estimate emitted ∧
    fee=ticks+(tips.time+estimate) ∧
    Streams g ll rr (inward v false i₀.point) (inward v true j₀.point)
      (rows patch.window.live).ret emitted fresh h spent work ∧
    time=(rows patch.window.live).time+(hook core).time+work+9

theorem Ledger.cost
    (ledger : Ledger patch v prior back tab read fetch blocks src fee g l r' xs h ys zs n) :
    5*ys.length+14*xs.length≤n := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,ordered,run,_⟩,_⟩ := ledger
  have := run.cost
  have := ordered.paid.1
  omega

theorem Release.ledger
    (run : Release patch v prior back tab read fetch blocks src fee g
      (atGuard b₀.point i₀.point) (atGuard b₀.point j₀.point) xs h n)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks)
    (res : Resident g hist prior) :
    ∃(k : Cut) (zs : Tape),Cover hist prior k.before ∧ Cover ss rev k.after ∧
      Window a₀.point b₀.point i₀.point j₀.point (inward v false i₀.point) (inward v true j₀.point) k ∧
      k.fresh=xs ∧ k.fresh.Perm (patch.window.live.slots++zs.map ready) ∧ zs.map ready⊆held rev ∧
      Ledger patch v prior back tab read fetch blocks src fee g
        (atGuard b₀.point i₀.point) (atGuard b₀.point j₀.point) xs h k.old zs n := by
  obtain ⟨core,ticks,price,emitted,work,scan,action,charged,⟨tm,spent,cost,merged,inserted,bill⟩,total⟩ := run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,located,_⟩ := pass
  obtain ⟨hd,md,tl,same,_⟩ := part.cut_archive prior
  rw [part.before.spans_blocks hd,part.after.spans_blocks tl] at located
  obtain ⟨rim,_⟩ := border (layout hist prior) part.live.order same action located
  obtain ⟨k,before,after,interval,image,sorted⟩ := shape patch same rim
  have main := forward_sorted patch.window.live
  have order : Ordered k.fresh :=
    (List.pairwise_append.mp (List.pairwise_append.mp after.1.sorted).2.1).1
  obtain ⟨_,out⟩ := merge main sorted order image
  rw [←ordinary patch.window.live,←(rows_read _).1,←(prepare _).1,←(prepare _).1] at out
  cases merged.unique out
  have valid := before.valid res
  obtain ⟨_,_,other,_⟩ := Links.execute (xs:=k.front) (zs:=k.back)
    (old:=k.old) (fresh:=k.fresh) valid after.1.sorted.unique
  have det : spent=k.old := by
    rw [interval.read valid.chain] at inserted
    exact spent_once inserted other
  subst spent
  have sub : emitted.map ready⊆held rev := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := rim
    rw [held,eq,List.map_append,List.map_append (l₁:=emitted)]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  exact ⟨k,emitted,before,after,interval,rfl,image,sub,core,ticks,price,work,scan,action,charged,
    ⟨tm,cost,merged,inserted,bill⟩,total⟩

end Spine
end DCH.Merger.ReversePatch
