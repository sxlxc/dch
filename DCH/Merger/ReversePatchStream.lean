module

public import DCH.Merger.ReversePatchSize
import Mathlib.Tactic

/-! Read each newly emitted descriptor exactly once into an installation packet. The ordinary and held producers use the same code. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReversePatch
open ReverseJobs ReverseWing

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}



open Links

def packet : Tape → TimeM ℕ Tape
  | [] => do
    TimeM.tick 1
    pure []
  | x::xs => do
    TimeM.tick 8
    let rest ← packet xs
    pure (ready x::rest)

theorem prepare (xs : Tape) :
    (packet xs).ret=xs.map ready ∧ (packet xs).time=8*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [packet,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,
      TimeM.time_pure,ih.1,ih.2,List.map_cons,List.length_cons]
    exact ⟨trivial,by omega⟩

def install (xs : Tape) : TimeM ℕ Store := do
  let zs ← packet xs
  Links.insert Links.empty none none zs

theorem initial (xs : Tape) (ok : (refs (xs.map ready)).Nodup) :
    Links.Valid (install xs).ret (xs.map ready) ∧
      (install xs).time+5*(xs.map ready).length=25*xs.length+5 := by
  obtain ⟨valid,cost⟩ := Links.build _ ok
  simp only [install,TimeM.ret_bind,TimeM.time_bind,(prepare xs).1,(prepare xs).2]
  rw [List.length_map] at cost ⊢
  exact ⟨valid,by omega⟩

def create (main reverse : Tape) : TimeM ℕ Twin := do
  TimeM.tick 6
  let a ← install main
  let b ← install reverse
  pure ⟨a,b⟩

theorem created (path : Sites table u w) (other : Opposite (K:=K) tab path.bands) :
    let run := create path.slots (flat other.blocks)
    run.ret.Valid path other ∧ run.time+5*count path other=25*count path other+16 := by
  obtain ⟨one,a⟩ := initial path.slots (by rw [ordinary]; exact slots_unique path)
  obtain ⟨two,b⟩ := initial _ (held_unique path other)
  rw [ordinary] at one a
  simp only [create,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  refine ⟨⟨one,two⟩,?_⟩
  rw [count,held,List.length_map]
  rw [List.length_map] at b
  omega

/-- The cut is a witness to how the two fingers delimit the old range.
The new range is supplied in the order of emission. Neither exterior is
an argument of the packet builder or linked loop. -/
def Rewrite (g h : Store) (xs ys : Tape) (limit work : ℕ) :=
  ∃(c : Cut) (t : ℕ),xs=c.before ∧ ys=c.after ∧ c.fresh.length≤limit ∧
    Run g (Links.last none c.front) (Links.first c.back none) (packet c.fresh).ret h
      (c.old.map ready) t ∧ work=(packet c.fresh).time+t

theorem Rewrite.paid {g h : Store} {xs ys : Tape} (run : Rewrite g h xs ys n time) :
    time+5*ys.length≤5*xs.length+25*n+7 := by
  obtain ⟨c,_,rfl,rfl,limit,action,rfl⟩ := run
  simp only [action.cost,(prepare c.fresh).1,(prepare c.fresh).2,Cut.before,Cut.after,
    List.length_append,List.length_map]
  omega

theorem rewrite_run {g : Store} {xs ys : Tape} (valid : Links.Valid g (xs.map ready))
    (nd : (refs (ys.map ready)).Nodup) (change : Change xs ys n) :
    ∃h work,Rewrite g h xs ys n work ∧ Links.Valid h (ys.map ready) := by
  obtain ⟨c,rfl,rfl,bound⟩ := change
  simp only [Cut.before,Cut.after,List.map_append] at valid nd ⊢
  obtain ⟨h,tick,run,ok⟩ := Links.execute valid nd
  have names (zs : Tape) : refs (zs.map ready)=refs zs := by rw [refs,List.map_map]; rfl
  rw [←(prepare c.fresh).1,Links.last,Links.first,names,names] at run
  exact ⟨h,_,⟨c,tick,rfl,rfl,bound,run,rfl⟩,ok⟩

end ReversePatch
end DCH.Merger
