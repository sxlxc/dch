module

public import DCH.Merger.HeldPublication
public import DCH.Merger.ReverseDoubleRead
public import DCH.Merger.ReestablishGuardBoundary
import Mathlib.Tactic

/-! Dispatch the open ends of Phase II. A single pass over the fused
stream locates the two extreme crossings and identifies a double cut.
Access the corresponding old reverse segment by the guard incidence. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay OracleArray TreeSplitter Reestablish
open scoped Classical
variable {S V T E : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable T}
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd T S K
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K

local notation "N" => PointCertificate T S K
local notation "C" => PointCertificate V S K
local notation "Old" => SiteEnd V S K
local notation "R" => discretize S K
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
variable {source : CandidateTable V} {v : SpliceView} {d : Bool} {x lo hi : ℝ}
  {p q : SiteEnd T S K} {s : HeldSites tab p q} {work : ℕ} {es : List (PhaseEvent T S K)}

open GuardIndex
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source
variable {read : GuardAccess} {low high : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T G)} {core out rest : List (HeldSegment S K tab)}
  {l r : Point} {f g : EdgeEquality S T G} {m n : HeldSegment S K source}

def inward (v : SpliceView) (d : Bool) (guard : Point) : Bool :=
  if d then v.rightEnd.any fun z => decide (guard.1<z.1)
  else v.leftEnd.any fun z => decide (z.1<guard.1)

def AtBoundary (d : Bool) (guard : Point) (stream : List Bnd) (hit : X) : Prop :=
  hit.point=guard ∨
    (if d then SiteBand.reversed (.equality hit) (.cut guard.1)
    else .reversed (.cut guard.1) (.equality hit))∈stream

theorem BoundaryCase.contact {lost : Bool} (b : BoundaryCase d x low stream f lost) :
    AtBoundary d low stream f := by
  cases b with
  | kept same _ => exact .inl same
  | opened placed => exact .inr placed

def volume (L : List Point) (stream : List Bnd) := (stream.map (SiteBand.reverseColumns L)).sum

theorem volume_of_band {b : Bnd} (m : b∈stream) : b.reverseColumns D≤volume D stream := by
  apply List.single_le_sum (fun n _ => Nat.zero_le n)
  exact List.mem_map_of_mem m

theorem AtBoundary.columns (hit : AtBoundary d low stream f) :
    openWidth D d low f.point≤volume D stream := by
  rcases hit with same|placed
  · rw [same]
    have zero : openColumns D low.1 low.1=0 := by simp [openColumns]
    cases d <;> exact zero.trans_le (Nat.zero_le _)
  · cases d <;> exact volume_of_band placed

/-- Each alternative reads two links to classify the old guards. The
boundary pass has a charge per packet even when both guards are outside.
All output lists represent linked splices with saved end handles. -/
inductive MarginRun (v : SpliceView) (read : GuardAccess) (low high : Point)
    (was : List Prior) (stream : List Bnd) : List Block → List Block → ℕ → Prop
  | closed (core : List Block) (offL : inward v false low=false) (offR : inward v true high=false) :
      MarginRun v read low high was stream core core (12*stream.length+26)
  | left {m : Prior} {f : X} {front : List Block} {n : ℕ} (core : List Block)
      (onL : inward v false low=true) (offR : inward v true high=false)
      (mem : m∈was) (key : m.b.point=low) (hit : AtBoundary false low stream f)
      (ran : OpenRead v read false m f.point front n) :
      MarginRun v read low high was stream core (front++core) (12*stream.length+26+n)
  | right {m : Prior} {f : X} {back : List Block} {n : ℕ} (core : List Block)
      (offL : inward v false low=false) (onR : inward v true high=true)
      (mem : m∈was) (key : m.a.point=high) (hit : AtBoundary true high stream f)
      (ran : OpenRead v read true m f.point back n) :
      MarginRun v read low high was stream core (core++back) (12*stream.length+26+n)
  | both {m n : Prior} {f g : X} {front back : List Block} {a b : ℕ} (core : List Block)
      (onL : inward v false low=true) (onR : inward v true high=true)
      (ml : m∈was) (mr : n∈was) (keyL : m.b.point=low) (keyR : n.a.point=high)
      (hitL : AtBoundary false low stream f) (hitR : AtBoundary true high stream g)
      (left : OpenRead v read false m f.point front a) (right : OpenRead v read true n g.point back b) :
      MarginRun v read low high was stream core (front++(core++back)) (12*stream.length+26+a+b)
  | joined {m n : Prior} {out : List Block} {a : ℕ}
      (onL : inward v false low=true) (onR : inward v true high=true)
      (ml : m∈was) (mr : n∈was) (keyL : m.b.point=low) (keyR : n.a.point=high)
      (gap : SiteBand.reversed (.cut low.1) (.cut high.1)∈stream)
      (ran : DoubleRead v read m n out a) :
      MarginRun v read low high was stream [] out (12*stream.length+26+a)

/-- The two anchors of an open repair occur in the portion of the
old list detached at publication. They can each retain a long wing. -/
def Detached (v : SpliceView) (low high : Point) (was left right : List Prior) : Prop :=
  ∃mid,was=left++(mid++right) ∧
    (inward v false low=true → ∃m,mid.head?=some m ∧ m.b.point=low) ∧
    (inward v true high=true → ∃m,mid.getLast?=some m ∧ m.a.point=high)

/-- Exact identity outside the portions visited by the repair. -/
def Restored (v : SpliceView) (low high : Point) (was : List Prior) (out rest : List Block) :=
  ∃left right, Detached v low high was left right ∧ Published left right out rest

theorem Restored.sub (ok : Restored v low high was out rest) : out <:+: rest := by
  obtain ⟨_,_,_,p⟩ := ok
  exact p.sub

def MiddleTrace (v : SpliceView) (low high : Point) (was : List Prior) (stream : List Bnd)
    (core out : List Block) (work : ℕ) : Prop :=
  ∀read : GuardAccess, read.Valid S V G K →
    ∃time, MarginRun v read low high was stream core out time ∧
      time≤34*work+40*volume D stream+5*v.fresh.length+12*stream.length+2426

def MarginTrace (v : SpliceView) (low high : Point) (was : List Prior) (stream : List Bnd)
    (core out : List Block) (work : ℕ) : Prop :=
  ∀read : GuardAccess, read.Valid S V G K →
    ∃patch time, MarginRun v read low high was stream core patch time ∧ Restored v low high was patch out ∧
      time≤34*work+40*volume D stream+5*v.fresh.length+12*stream.length+2426

theorem MiddleTrace.lift {left right : List Prior}
    (t : MiddleTrace v low high was stream core out work)
    (cut : Detached v low high was left right) (copy : Published left right out rest) :
    MarginTrace v low high was stream core rest work := by
  intro read valid
  obtain ⟨n,ran,bill⟩ := t read valid
  exact ⟨out,n,ran,⟨left,right,cut,copy⟩,bill⟩

theorem inward_left (h : v.leftEnd=some l) (pos : l.1<low.1) : inward v false low=true := by
  simp [inward,h,pos]

theorem inward_right (h : v.rightEnd=some r) (pos : high.1<r.1) : inward v true high=true := by
  simp [inward,h,pos]

theorem outside_left (h : v.leftEnd=some l) (pos : low.1<l.1) : inward v false low=false := by
  simp [inward,h,pos.asymm]

theorem outside_right (h : v.rightEnd=some r) (pos : r.1<high.1) : inward v true high=false := by
  simp [inward,h,pos.asymm]

theorem MiddleTrace.closed (offL : inward v false low=false) (offR : inward v true high=false) :
    MiddleTrace v low high was stream core core 0 := by
  intro read _
  exact ⟨_,.closed core offL offR,by omega⟩

theorem MiddleTrace.left (onL : inward v false low=true) (offR : inward v true high=false)
    (mem : m∈was) (key : m.b.point=low) (hit : AtBoundary false low stream f)
    (ready : ReadOpening v G false m f.point out work) :
    MiddleTrace v low high was stream core (out++core) work := by
  intro read valid
  obtain ⟨time,ran,bill⟩ := ready read valid
  have columns := hit.columns (K:=K)
  change time≤34*work+20*openWidth D false m.b.point f.point+1200 at bill
  rw [key] at bill
  exact ⟨_,.left core onL offR mem key hit ran,by omega⟩

theorem MiddleTrace.right (offL : inward v false low=false) (onR : inward v true high=true)
    (mem : m∈was) (key : m.a.point=high) (hit : AtBoundary true high stream f)
    (ready : ReadOpening v G true m f.point out work) :
    MiddleTrace v low high was stream core (core++out) work := by
  intro read valid
  obtain ⟨time,ran,bill⟩ := ready read valid
  have columns := hit.columns (K:=K)
  change time≤34*work+20*openWidth D true m.a.point f.point+1200 at bill
  rw [key] at bill
  exact ⟨_,.right core offL onR mem key hit ran,by omega⟩

theorem MiddleTrace.both {second : ℕ} (onL : inward v false low=true) (onR : inward v true high=true)
    (ml : m∈was) (mr : n∈was) (keyL : m.b.point=low) (keyR : n.a.point=high)
    (hitL : AtBoundary false low stream f) (hitR : AtBoundary true high stream g)
    (left : ReadOpening v G false m f.point out work) (right : ReadOpening v G true n g.point rest second) :
    MiddleTrace v low high was stream core (out++(core++rest)) (work+second) := by
  intro read valid
  obtain ⟨a,pre,bill₁⟩ := left read valid
  obtain ⟨b,post,bill₂⟩ := right read valid
  have one := hitL.columns (K:=K)
  have two := hitR.columns (K:=K)
  change a≤34*work+20*openWidth D false m.b.point f.point+1200 at bill₁
  change b≤34*second+20*openWidth D true n.a.point g.point+1200 at bill₂
  rw [keyL] at bill₁
  rw [keyR] at bill₂
  exact ⟨_,.both core onL onR ml mr keyL keyR hitL hitR pre post,by omega⟩

theorem MiddleTrace.joined (onL : inward v false low=true) (onR : inward v true high=true)
    (ml : m∈was) (mr : n∈was) (keyL : m.b.point=low) (keyR : n.a.point=high)
    (gap : SiteBand.reversed (.cut low.1) (.cut high.1)∈stream)
    (ready : ReadDouble v G m n out work) :
    MiddleTrace v low high was stream [] out work := by
  intro read valid
  obtain ⟨a,ran,bill⟩ := ready read valid
  have columns : openColumns D low.1 high.1≤volume D stream := volume_of_band gap
  rw [keyL,keyR] at bill
  exact ⟨_,.joined onL onR ml mr keyL keyR gap ran,by omega⟩

end DCH.Merger.Historical
