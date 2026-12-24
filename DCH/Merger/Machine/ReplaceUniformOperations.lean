module

public import DCH.Merger.Machine.ReplaceUniformCosts
import Mathlib.Tactic

/-! Choose one natural charge from the actual finite-domain runs of Replace. The choice only narrows the permitted interpretations. Report order, stable names, and the bound on peak space follow from the underlying run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
open Filter
open Specialized (Setting)
open scoped Classical

local notation "arena_" => (Ultrafilter.toFilter (Scale.filter Online.scale))

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {w : State Online.scale} {out : CallResult (State Online.scale)} {loc : LocatorTable} {M : Meter}
local notation "J" => I.replace d p L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "newNames_" => Tie.Book.extend (State.serial w) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))
local notation "first_" => Tie.Book.first I
local notation "before_" => 1+I.left.length+I.right.length
local notation "actual_" => Operations.replace (ops M) w d (LocatorTable.locate loc p) L

theorem create_correct (legal : I.Legal) (run : (ops M).create I.left I.right out) :
    Rep out.state I (table out.state first_) ∧ out.output=I.visible.map first_ ∧
    out.time+potential M out.state≤rate M*(before_) ∧ out.peak≤rate M*(before_) := by
  obtain ⟨rep,ordered,cost,peak⟩ := Symbolic.create_correct (scale:=Online.scale) legal run
  have bound := (extra_bound M out.state).trans (Nat.mul_le_mul_left M.rate rep.live)
  refine ⟨rep,ordered,?_,peak.trans (Nat.mul_le_mul_right _ (rate_le M))⟩
  rw [potential,←Nat.add_assoc,rate,Nat.add_mul,Nat.add_mul,Nat.mul_assoc M.rate]
  exact (Nat.add_le_add cost bound).trans (Nat.le_add_right ..)

theorem replace_total (M : Meter) (ready : Rep w I loc) (edit : LegalReplace I d p L) :
    ∃out,(ops M).replace w d (loc.locate p) L out := by
  obtain ⟨r,run⟩ := Symbolic.replace_total ready edit
  let P := fun k s => ∃m : s∈r.state.support,
    Measured M w d (loc.locate p) L k s (project r s m)
  let bound := extra M w+M.rate*(1+L.length+r.output.length)
  have small : ∀ᶠ s in arena_,∃k≤bound,P k s := by
    have live : ∀ᶠ s in arena_,s∈r.state.support := r.state.large
    filter_upwards [live,extra_eq M w,M.calls I d p L ready.legal edit] with s m old good
    obtain ⟨fresh,n,exec⟩ := run s m
    obtain ⟨_,before⟩ := old
    obtain ⟨domain,rep⟩ := ready.members s n
    obtain ⟨⟨k,added⟩,cost⟩ := good _ _ _ domain (fits domain fresh) rep exec
    have limit := (Nat.le_add_right _ _).trans (cost k added)
    rw [before] at limit
    exact ⟨k,limit,m,fresh,n,exec,added⟩
  obtain ⟨k,_,many⟩ := fixed_count bound P small
  obtain ⟨root,selected⟩ := many.exists
  let restricted : State Online.scale :=
    ⟨{s | P k s},many,fun s m => r.state.view s (show P k s from m).choose,root,selected,
      r.state.credit,r.state.volume,r.state.serial,
      fun s m => r.state.uniform s (show P k s from m).choose⟩
  refine ⟨_,{r with state:=restricted},k,?_,rfl⟩
  exact fun s m => (show P k s from m).choose_spec

private theorem combine {base added initial old final next u v n : ℕ}
    (clock : base+final ≤ initial+u*n) (extra : added+next ≤ old+v*n) :
    base+added+(final+next) ≤ initial+old+(u+v*u+2*v)*n := by
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

private theorem room {peak k outer new old after u v base packet : ℕ}
    (resident : old≤v*(u*base)) (time : k+after≤old+v*packet)
    (space : peak≤u*new) (input : base≤new) (report : packet≤2*new)
    (same : outer=peak+k) : outer≤(u+v*u+2*v)*new := by
  have credit := resident.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ input))
  have volume := Nat.mul_le_mul_left v report
  rw [Nat.mul_left_comm] at volume
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc v,Nat.mul_assoc 2]
  omega

theorem replace_correct (ready : Rep w I loc) (edit : LegalReplace I d p L)
    (run : actual_ out) :
    Rep out.state (J) (table out.state newNames_) ∧ out.output=(report_).map newNames_ ∧
    (∀q∈I.visible,q∈(J).visible → newNames_ q=loc.locate q) ∧
    out.time+potential M out.state≤potential M w+rate M*(1+L.length+out.output.length) ∧
    out.peak≤rate M*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨r,k,exec,rfl⟩ := run
  obtain ⟨ok,order,stable,cost,peak⟩ := Symbolic.replace_correct ready edit (forget exec)
  have both := combine cost (measured ready edit exec)
  refine ⟨ok,order,stable,both,?_⟩
  have cap := (extra_bound M w).trans (Nat.mul_le_mul_left M.rate ready.live)
  apply room cap (measured ready edit exec) peak (Nat.le_add_right ..) _ rfl
  have small : (report_).length≤I.left.length+I.right.length+L.length := (List.length_filter_le _ _).trans
    ((SharedHandle.Creation.visible_length (J)).trans (result_count I d p L))
  rw [order,List.length_map]
  omega

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Uniform
