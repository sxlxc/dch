module

public import DCH.Merger.ReversePatchRecords
public import DCH.Merger.Machine.ReverseBoundaryAction
import Mathlib.Tactic

/-! Record the new handles at the constructors of Phase II. A repaired wing contributes only the result of its anchor read. Each extension, joined gap and core contributes its new records. Concatenation describes the order of these streams, consumed by the charged packet walk. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseJobs ReverseWing

variable {S T V : Finset Point} {H K : Finset Shortcut} {source : CandidateTable V}
  {tab : CandidateTable T} {v : SpliceView} {low high : Point} {read : GuardAccess}
  {was mid : List (HeldSegment S K source)} {m k : HeldSegment S K source}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {time : ℕ}
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "N" => PointCertificate T S K
local notation "X" => EdgeEquality S T H
local notation "Bnd" => SiteBand S T H
variable {j : ℝ} {p q : SiteEnd V S K} {e f : SiteEnd T S K}
  {finger : Cursor (UpperChain (discretize S K)) j} {dir : Bool}
  {old : HeldSites source p q} {side : HeldSites tab e f}

inductive WingOutput (v : SpliceView) {tab : CandidateTable V} {rows : CandidateTable T}
    (finger : Cursor D j) :
    Bool → {p q : Old} → HeldSites tab p q → {p' q' : End} → HeldSites rows p' q' → ℕ → Tape → Prop
  | left {p m q : Old} {p' m' q' : End}
      (head : HeldSites tab p m) (c : HeldCell tab m q)
      (front : HeldSites rows p' m') (result : HeldSites rows m' q')
      (same : ReverseWing.tokens front=ReverseWing.tokens head) {n}
      (action : AnchorRead v false finger c result n) :
      WingOutput v finger false (head.append (.step c (.done _))) (front.append result) (n+12) (tokens result)
  | right {p m q : Old} {p' m' q' : End}
      (c : HeldCell tab p m) (tail : HeldSites tab m q)
      (result : HeldSites rows p' m') (back : HeldSites rows m' q')
      (same : ReverseWing.tokens back=ReverseWing.tokens tail) {n}
      (action : AnchorRead v true finger c result n) :
      WingOutput v finger true (.step c tail) (result.append back) (n+12) (tokens result)

theorem wing_output (run : WingRead v finger dir old side time) :
    ∃rows,WingOutput v finger dir old side time rows := by
  cases run with
  | left h c a r eq action => exact ⟨_,.left h c a r eq action⟩
  | right c h r a eq action => exact ⟨_,.right c h r a eq action⟩

inductive SideOutput (v : SpliceView) (read : GuardAccess) {source : CandidateTable V} {tab : CandidateTable T} :
    Bool → HeldSegment S K source → Point → List (HeldSegment S K tab) → ℕ → Tape → Prop
  | left {a b : Y₀} {c f : Y} {shield : C} {u : N}
      (before : HeldSites source (.equality a) (.equality b))
      (head : HeldSites source (.equality a) (.selected shield))
      (old : Archived source (.selected shield) (.equality b))
      (piece : before.LastOpen head old) (same : u.origin=shield.origin) (kept : f.point=a.point)
      {walk atSide inside emitted} {cur : Cursor D shield.origin.1}
      (loaded : ShieldWalk (S:=S) (K:=K) read b.point shield.origin.1 false cur walk)
      (side : HeldSites tab (.equality f) (.selected u)) (core : HeldSites tab (.selected u) (.equality c))
      (repair : WingOutput v cur false head side atSide emitted)
      (extend : ExtendRead v false old.saved.rows c.point.1 cur core inside) :
      SideOutput v read false ⟨a,b,before⟩ c.point [⟨f,c,side.append core⟩] (walk+atSide+inside+18)
        (emitted++tokens core)
  | right {a b : Y₀} {c f : Y} {shield : C} {u : N}
      (before : HeldSites source (.equality a) (.equality b))
      (tail : HeldSites source (.selected shield) (.equality b))
      (old : Archived source (.equality a) (.selected shield))
      (piece : before.FirstOpen tail old) (same : u.origin=shield.origin) (kept : f.point=b.point)
      {walk atSide inside emitted} {cur : Cursor D shield.origin.1}
      (loaded : ShieldWalk (S:=S) (K:=K) read a.point shield.origin.1 true cur walk)
      (side : HeldSites tab (.selected u) (.equality f)) (core : HeldSites tab (.equality c) (.selected u))
      (repair : WingOutput v cur true tail side atSide emitted)
      (extend : ExtendRead v true old.saved.rows c.point.1 cur core inside) :
      SideOutput v read true ⟨a,b,before⟩ c.point [⟨c,f,core.append side⟩] (walk+atSide+inside+18)
        (tokens core++emitted)

theorem side_output (run : OpenRead v read dir m low out time) :
    ∃rows,SideOutput v read dir m low out time rows := by
  cases run with
  | left before head old piece same kept loaded side core repair build =>
    obtain ⟨_,w⟩ := wing_output repair
    exact ⟨_,.left before head old piece same kept loaded side core w build⟩
  | right before tail old piece same kept loaded side core repair build =>
    obtain ⟨_,w⟩ := wing_output repair
    exact ⟨_,.right before tail old piece same kept loaded side core w build⟩

inductive JointOutput (v : SpliceView) (read : GuardAccess) {source : CandidateTable V} {tab : CandidateTable T} :
    HeldSegment S K source → HeldSegment S K source → List (HeldSegment S K tab) → ℕ → Tape → Prop
  | join {a b c f : Y₀} {i j : C} {u z : N} {start stop : Y}
      (before : HeldSites source (.equality a) (.equality b))
      (after : HeldSites source (.equality c) (.equality f))
      (head : HeldSites source (.equality a) (.selected i)) (tail : HeldSites source (.selected j) (.equality f))
      (lo : Archived source (.selected i) (.equality b)) (hi : Archived source (.equality c) (.selected j))
      (one : before.LastOpen head lo) (two : after.FirstOpen tail hi)
      (first : u.origin=i.origin) (last : z.origin=j.origin)
      (keepL : start.point=a.point) (keepR : stop.point=f.point)
      {walkL walkR atLeft atRight inside firstRows lastRows} {left : Cursor D i.origin.1} {right : Cursor D j.origin.1}
      (lower : ShieldWalk (S:=S) (K:=K) read b.point i.origin.1 false left walkL)
      (upper : ShieldWalk (S:=S) (K:=K) read c.point j.origin.1 true right walkR)
      (front : HeldSites tab (.equality start) (.selected u))
      (core : HeldSites tab (.selected u) (.selected z))
      (back : HeldSites tab (.selected z) (.equality stop))
      (side₁ : WingOutput v left false head front atLeft firstRows)
      (side₂ : WingOutput v right true tail back atRight lastRows)
      (inner : JoinRead v lo hi left core inside) :
      JointOutput v read ⟨a,b,before⟩ ⟨c,f,after⟩ [⟨start,stop,front.append (core.append back)⟩]
        (walkL+walkR+atLeft+atRight+inside+26) (firstRows++(tokens core++lastRows))

theorem joint_output (run : DoubleRead v read m k out time) :
    ∃rows,JointOutput v read m k out time rows := by
  cases run with
  | join before after head tail lo hi one two first last keepL keepR
      lower upper front core back side₁ side₂ inner =>
    obtain ⟨_,a⟩ := wing_output side₁
    obtain ⟨_,b⟩ := wing_output side₂
    exact ⟨_,.join before after head tail lo hi one two first last keepL keepR
      lower upper front core back a b inner⟩


open Physical.PaperReplace.EqualityIndex
variable {tip₁ tip₂ : Option Point}

inductive Output (v : SpliceView) (read : GuardAccess) (low high : Point)
    (before : List (HeldSegment S K source)) :
    Option Point → Option Point → List (HeldSegment S K tab) → List (HeldSegment S K tab) → ℕ → Tape → Prop
  | closed {l r : Option Point} (core : List Block) (offL : inward v false low=false) (offR : inward v true high=false) :
      Output v read low high before l r core core 26 (flat core)
  | left {m : Prior} {front : List Block} {hit : Point} {r : Option Point} {n : ℕ} {output : Tape}
      (core : List Block) (onL : inward v false low=true) (offR : inward v true high=false)
      (mem : m∈before) (key : m.b.point=low) (ran : SideOutput v read false m hit front n output) :
      Output v read low high before (some hit) r core (front++core) (26+n) (output++flat core)
  | right {m : Prior} {back : List Block} {hit : Point} {l : Option Point} {n : ℕ} {output : Tape}
      (core : List Block) (offL : inward v false low=false) (onR : inward v true high=true)
      (mem : m∈before) (key : m.a.point=high) (ran : SideOutput v read true m hit back n output) :
      Output v read low high before l (some hit) core (core++back) (26+n) (flat core++output)
  | both {m n : Prior} {front back : List Block} {x y : Point} {a b : ℕ} {fr bk : Tape}
     (core : List Block) (onL : inward v false low=true) (onR : inward v true high=true)
      (ml : m∈before) (mr : n∈before) (keyL : m.b.point=low) (keyR : n.a.point=high)
      (left : SideOutput v read false m x front a fr) (right : SideOutput v read true n y back b bk) :
      Output v read low high before (some x) (some y) core (front++(core++back)) (26+a+b)
        (fr++(flat core++bk))
  | joined {m n : Prior} {result : List Block} {a : ℕ} {output : Tape}
     (onL : inward v false low=true) (onR : inward v true high=true)
      (ml : m∈before) (mr : n∈before) (keyL : m.b.point=low) (keyR : n.a.point=high)
      (ran : JointOutput v read m n result a output) :
      Output v read low high before none none [] result (26+a) output

theorem output (run : BoundaryAction v read low high was tip₁ tip₂ core out time) :
    ∃rows,Output v read low high was tip₁ tip₂ core out time rows := by
  cases run with
  | closed core a b => exact ⟨_,.closed core a b⟩
  | left core a b mem key action =>
    obtain ⟨_,e⟩ := side_output action
    exact ⟨_,.left core a b mem key e⟩
  | right core a b mem key action =>
    obtain ⟨_,e⟩ := side_output action
    exact ⟨_,.right core a b mem key e⟩
  | both core a b ml mr kl kr l r =>
    obtain ⟨_,e⟩ := side_output l
    obtain ⟨_,f⟩ := side_output r
    exact ⟨_,.both core a b ml mr kl kr e f⟩
  | joined a b ml mr kl kr action =>
    obtain ⟨_,e⟩ := joint_output action
    exact ⟨_,.joined a b ml mr kl kr e⟩

theorem predicted (run : MarginRun v read low high was stream core out time) :
    ∃l r n rows,Output v read low high was l r core out n rows ∧ n≤time := by
  cases run with
  | closed core a b => exact ⟨none,none,_,_,.closed core a b,by omega⟩
  | left core a b mem key _ action =>
    obtain ⟨_,e⟩ := side_output action
    exact ⟨_,none,_,_,.left core a b mem key e,by omega⟩
  | right core a b mem key _ action =>
    obtain ⟨_,e⟩ := side_output action
    exact ⟨none,_,_,_,.right core a b mem key e,by omega⟩
  | both core a b ml mr kl kr _ _ l r =>
    obtain ⟨_,e⟩ := side_output l
    obtain ⟨_,f⟩ := side_output r
    exact ⟨_,_,_,_,.both core a b ml mr kl kr e f,by omega⟩
  | joined a b ml mr kl kr _ action =>
    obtain ⟨_,e⟩ := joint_output action
    exact ⟨_,_,_,_,.joined a b ml mr kl kr e,by omega⟩

end Spine
end DCH.Merger.ReversePatch
