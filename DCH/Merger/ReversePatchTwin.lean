module

public import DCH.Merger.ForwardSearchSlots
public import DCH.Merger.ReversePatchExecute
public import DCH.Merger.ExchangeRecords
import Mathlib.Tactic

/-! Two physical threads supporting either orientation. Each held join uses its saved cursor when read in the ordinary direction. Reorientation exchanges the roots and never walks a mapped list. -/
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



/-- Decoding a handle uses the cursor in a suspended join. The map on
lists below describes the contents of a thread, not an operation on it. -/
def decode : SearchToken → SearchToken
  | .numeric n c t => .numeric n c t
  | .gap keys closed => .numeric keys.length closed.colors (cursorOf closed)

def ready (x : Slot) : Slot := (x.1,x.2.1,decode x.2.2.1,x.2.2.2)

theorem active (cell : HeldCell tab p q) :
    numericToken cell.active.saved=decode (token cell) := by
  cases cell with
  | payload => rfl
  | joined i j read state sep full rows frame keys =>
    exact searchCast_token (GapState.same_size state keys) state.splitter.colors (cursorOf state.splitter)

def label (v : Exchange.Record table T H) : Slot := (v.lo.point,v.hi.point,token v.handle,signal v.lo,signal v.hi)

theorem label_active (v : Exchange.Record table T H) : label v.active=ready (label v) :=
  congrArg (fun t => (v.lo.point,v.hi.point,t,signal v.lo,signal v.hi)) (active v.handle)

theorem label_stored (s : HeldSites tab p q) : (Exchange.stored s).map label=tokens s := by
  induction s with
  | done => rfl
  | step c _ ih => exact congrArg (_::·) ih

theorem label_outside {bs : List (SiteBand S T H)} (other : Opposite (K:=K) tab bs) :
    (Exchange.outside other).map label=flat other.blocks := by
  induction other with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ s _ ih =>
    rw [Exchange.outside,List.map_append,label_stored,ih]
    rfl

theorem label_inside (s : Sites table u w) : (Exchange.inside s).map label=s.slots := by
  induction s with
  | done => rfl
  | step c _ ih =>
    cases c with
    | forward => exact congrArg (_::·) ih
    | reverse => exact ih

theorem ordinary (s : Sites table u w) : s.slots.map ready=s.slots := by
  induction s with
  | done => rfl
  | step c _ ih =>
    cases c with
    | forward => exact congrArg (_::·) ih
    | reverse => exact ih

def held {bs : List (SiteBand S T H)} (other : Opposite (K:=K) tab bs) :=
  (flat other.blocks).map ready

theorem swapped {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (ok : Exchange.Swapped ss rev next back) :
    next.slots=held rev ∧ held back=ss.slots := by
  constructor
  · rw [←label_inside,ok.forward,held,←label_outside,List.map_map,List.map_map]
    exact List.map_congr_left (fun x _ => label_active x)
  · rw [held,←label_outside,ok.reverse,label_inside,ordinary]

structure Twin where
  front : Links.Store
  back : Links.Store

def Twin.flip (a : Twin) : Twin := ⟨a.back,a.front⟩

def Twin.Valid (a : Twin) (s : Sites table u w) (other : Opposite (K:=K) tab s.bands) :=
  Links.Valid a.front s.slots ∧ Links.Valid a.back (held other)

theorem Twin.Valid.turn {a : Twin} (old : a.Valid ss rev)
    {next : Sites tab p q} {back : Opposite (K:=H) table next.bands}
    (ok : Exchange.Swapped ss rev next back) : a.flip.Valid next back := by
  unfold Twin.Valid
  rw [(swapped ok).1,(swapped ok).2]
  exact ⟨old.2,old.1⟩

end ReversePatch
end DCH.Merger
