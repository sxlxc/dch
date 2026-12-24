module

public import DCH.Merger.ReverseJobJoin
public import DCH.Merger.ReverseJobCore
import Mathlib.Tactic

/-! Every inward guard has a job extending to the recovered equality or the opposite opening. Closed bands and the two open ends share a single ordered queue. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReverseJobs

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

def LeftJobs (T : Finset Point) (low high : Point) (was : List Prior)
    (stream : List (SiteBand S T H)) (js : List Job) :=
  ∃m∈was,m.b.point=low ∧ ∃j∈js,LeftLimit (T:=T) m j.lo ∧
    ((∃e,AtBoundary false low stream e ∧ j.hi=e.point.1) ∨
      ∃k∈was,k.a.point=high ∧ RightLimit (T:=T) k j.hi)

def RightJobs (T : Finset Point) (low high : Point) (was : List Prior)
    (stream : List (SiteBand S T H)) (js : List Job) :=
  ∃m∈was,m.a.point=high ∧ ∃j∈js,RightLimit (T:=T) m j.hi ∧
    ((∃e,AtBoundary true high stream e ∧ j.lo=e.point.1) ∨
      ∃k∈was,k.b.point=low ∧ LeftLimit (T:=T) k j.lo)

structure Windows (v : SpliceView) (low high : Point) (was : List Prior)
    (stream : List (SiteBand S T H)) (core : List Block) (js : List Job) : Prop where
  covered : Covered core js
  left : inward v false low=true → LeftJobs T low high was stream js
  right : inward v true high=true → RightJobs T low high was stream js

theorem Covered.enlarge {ys : List Job} (cov : Covered core js) (sub : js⊆ys) : Covered core ys := by
  intro b mb
  obtain ⟨j,mj,eq⟩ := cov _ mb
  exact ⟨j,sub mj,eq⟩

theorem margins (in_ : Batch core js t n) (cov : Covered core js)
    (acts : MarginRun v read low high was stream core out time) :
    ∃ys a,Batch out ys a (n+time) ∧ Windows v low high was stream core ys := by
  cases acts with
  | closed _ l r => exact ⟨_,_,in_.more (by omega),cov,by simp [l],by simp [r]⟩
  | left _ on off mem key at_ run =>
    obtain ⟨A,ta,one,j,mj,bnd,eq⟩ := open_left run
    exact ⟨_,_,(one.append in_).more (by omega),cov.enlarge (List.subset_append_right _ _),
      fun _ => ⟨_,mem,key,j,List.mem_append_left _ mj,bnd,.inl ⟨_,at_,eq⟩⟩,by simp [off]⟩
  | right _ off on mem key at_ run =>
    obtain ⟨B,tb,two,j,mj,bnd,eq⟩ := open_right run
    exact ⟨_,_,(in_.append two).more (by omega),cov.enlarge (List.subset_append_left _ _),by simp [off],
      fun _ => ⟨_,mem,key,j,List.mem_append_right _ mj,bnd,.inl ⟨_,at_,eq⟩⟩⟩
  | both _ on₁ on₂ ml mr keyL keyR hitL hitR left right =>
    obtain ⟨A,ta,one,i,mi,bndL,eqL⟩ := open_left left
    obtain ⟨B,tb,two,j,mj,bndR,eqR⟩ := open_right right
    exact ⟨_,_,(one.append (in_.append two)).more (by omega),
      cov.enlarge (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_right _ _)),
      fun _ => ⟨_,ml,keyL,i,List.mem_append_left _ mi,bndL,.inl ⟨_,hitL,eqL⟩⟩,
      fun _ => ⟨_,mr,keyR,j,List.mem_append_right _ (List.mem_append_right _ mj),bndR,.inl ⟨_,hitR,eqR⟩⟩⟩
  | joined on₁ on₂ ml mr keyL keyR gap run =>
    obtain ⟨A,t,batch,j,mj,bndL,bndR⟩ := open_both run
    exact ⟨_,_,batch.more (by omega),by simp [Covered],
      fun _ => ⟨_,ml,keyL,j,mj,bndL,.inr ⟨_,mr,keyR,bndR⟩⟩,
      fun _ => ⟨_,mr,keyR,j,mj,bndR,.inr ⟨_,ml,keyL,bndL⟩⟩⟩

end ReverseJobs

end DCH.Merger
