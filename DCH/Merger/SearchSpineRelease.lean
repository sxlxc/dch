module

public import DCH.Merger.SearchSpineStep
import Mathlib.Tactic

/-! Return the very list of handles fed to the insertion pass,
so subsequent routines can use it without walking either exterior.
The length bound is charged to this execution's merge. -/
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

open PointerMachine
variable {src : PacketStream PhaseRef} {fee : ℕ}
variable {g h : Links.Store} {ll rr : Links.Ref}


theorem Merge.unique (one : Merge xs ys zs t) (two : Merge xs ys cs n) : zs=cs := by
  induction one generalizing cs n with
  | done => cases two; rfl
  | left a _ ih =>
    cases two with
    | left _ rest => exact congrArg (_::·) (ih rest)
    | right b _ => exact (lt_asymm a b).elim
  | right a _ ih =>
    cases two with
    | left b _ => exact (lt_asymm a b).elim
    | right _ rest => exact congrArg (_::·) (ih rest)

def Publish (g : Links.Store) (l r : Links.Ref) (left right : Bool) (xs ys zs : Tape)
    (h : Links.Store) (work : ℕ) :=
  let f := fingers g l r left right
  ∃mergeTime spent t,
    Merge (packet xs).ret (packet ys).ret zs mergeTime ∧
    Links.Run g f.ret.1 f.ret.2 zs h spent t ∧
    work=f.time+(packet xs).time+(packet ys).time+mergeTime+t+6

theorem published {left right : Bool} (run : Exec g ll rr left right xs ys h n)
    (front : Ordered (xs.map ready)) (back : Ordered (ys.map ready))
    (order : Ordered zs) (emit : zs.Perm ((xs.map ready)++(ys.map ready))) :
    Publish g ll rr left right xs ys zs h n ∧ 14*zs.length≤n := by
  obtain ⟨us,t,spent,k,merged,inserted,cost⟩ := run
  obtain ⟨_,found⟩ := merge front back order emit
  rw [←(prepare xs).1,←(prepare ys).1] at found
  cases merged.unique found
  have := merged.paid.1
  exact ⟨⟨t,spent,k,merged,inserted,cost⟩,by omega⟩

def Release (patch : ArchivePatch part ss written) (v : SpliceView)
    (prior : Opposite (K:=K) source hist.bands)
    (back : ColumnArray (UpperChain T)) (tab : CandidateTable T)
    (read : GuardAccess) (fetch : ReadCross) (blocks : List (HeldSegment S K tab))
    (src : PacketStream PhaseRef) (fee : ℕ)
    (g : Links.Store) (ll rr : Links.Ref) (zs : Tape) (h : Links.Store) (time : ℕ) :=
  let tips := boundaryPackets fetch i₀.point j₀.point src.bands
  ∃core ticks estimate emitted work,
    CoreCall K S tab fetch back src core ticks ∧
    Output v read i₀.point j₀.point prior.blocks tips.ret.1 tips.ret.2 core blocks estimate emitted ∧
    fee=ticks+(tips.time+estimate) ∧
    Publish g ll rr (inward v false i₀.point) (inward v true j₀.point)
      (rows patch.window.live).ret emitted zs h work ∧
    time=(rows patch.window.live).time+(hook core).time+work+9

theorem Release.erase
    (run : Release patch v prior back tab read fetch blocks src fee g ll rr zs h n) :
    Update patch v prior back tab read fetch blocks src fee g ll rr h n := by
  obtain ⟨core,ticks,price,emitted,work,scan,action,charged,out,total⟩ := run
  exact ⟨core,ticks,price,emitted,work,scan,action,charged,⟨zs,out⟩,total⟩

theorem Update.release (run : Update patch v prior back tab read fetch blocks src fee g ll rr h n)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks) :
    ∃k : Cut,Cover hist prior k.before ∧ Cover ss rev k.after ∧
      Window a₀.point b₀.point i₀.point j₀.point (inward v false i₀.point) (inward v true j₀.point) k ∧
      Release patch v prior back tab read fetch blocks src fee g ll rr k.fresh h n ∧
      14*k.fresh.length≤n := by
  obtain ⟨core,ticks,price,emitted,work,scan,action,charged,out,total⟩ := run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,located,_⟩ := pass
  obtain ⟨hd,md,tl,same,_⟩ := part.cut_archive prior
  rw [part.before.spans_blocks hd,part.after.spans_blocks tl] at located
  obtain ⟨rim,_⟩ := border (layout hist prior) part.live.order same action located
  obtain ⟨k,before,after,interval,image,sorted⟩ := shape patch same rim
  have main := forward_sorted patch.window.live
  rw [←ordinary patch.window.live,←(rows_read _).1] at image main
  have order : Ordered k.fresh :=
    (List.pairwise_append.mp (List.pairwise_append.mp after.1.sorted).2.1).1
  obtain ⟨sent,bill⟩ := published out main sorted order image
  exact ⟨k,before,after,interval,⟨core,ticks,price,emitted,work,scan,action,charged,sent,total⟩,by omega⟩

end Spine
end DCH.Merger.ReversePatch
