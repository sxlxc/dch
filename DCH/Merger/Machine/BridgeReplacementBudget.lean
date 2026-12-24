module

public import DCH.Merger.Machine.BridgeBatchCharges

/-! Amortized native cost of the full replacement bridge program.
The exact run pays for each finite request, all four ray checks, the gap
and release of every captured row, including edits which expose no point. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay RayScan
open FiniteQueue (Ticket)
open scoped Classical

def perTicket (f : Fin 9) :=
  Caller.allowance (R+R) F+(assign (.copy 36 37) : Code).cost+1+
  CrossingRoute.gate.cost+2+max CrossingRoute.searchOverhead (Retarget.rebindCost f)+FiniteQueue.next.cost+4
def fixedCost (f : Fin 9) := FiniteQueue.mark.cost+passToll f allRays+finishToll f+4
def potentialScale := 19*(iteration.cost+2)

theorem tick_budget (f : Fin 9) (os : List (Option ExecutedSearch)) :
    (os.map (tick f)).sum≤os.length*perTicket f+(os.map gapTime).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have each := CrossingRoute.binding_overhead f o
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    dsimp only [tick,perTicket] at *;omega

variable {I : Inputs} {d : Bool} {v : SpliceView} {fresh pre post : List Point}
local notation "J" => I.replace d v.old fresh
local notation "V" => List.toFinset (I.side d)
local notation "S" => List.toFinset (I.side (!d))
local notation "T" => List.toFinset (Inputs.side J d)

private theorem charged (W : Context) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (ok : I.Legal) (legal : LegalReplace I d v.old fresh) (shape : v.Valid V T) (gone : v.old∉(J).points)
    (cut : I.visible=pre++v.old::post) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive J) (P : SeedPacket V S v.old) (keys : ∀g,savedPairs (W.bank g)=P.pairs v d g)
    (old new_ : Finset Point) (keep : PreservesSelections I J old new_) (csp : ℕ)
    (ls : SearchList) (nodup : (ls.map Prod.fst).Nodup) (cert : ∀u∈ls,Certified W I J v.old u)
    (gap : Option ExecutedSearch) (extra : ∀e∈gap,Launched J W.bank e ∧ Needed I J post e.finish) :
    (ls.map charge).sum+gapTime gap+bridgePotential J new_ csp*potentialScale≤
      (2*fresh.length+21)*searchCost 0+(bridgePotential I old csp+fresh.length*(csp+4)+16)*potentialScale := by
  classical
  by_cases any : Nonempty ExecutedSearch
  · let Z := (ls.map Prod.fst).toFinset
    let run (z : Tagged) := if h : ∃w,(z,w)∈ls then h.choose else Classical.choice any
    have real (z : Tagged) (m : z∈Z) : (z,run z)∈ls := by
      obtain ⟨⟨_,w⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
      have valid : ∃v,(_,v)∈ls := ⟨w,hm⟩
      simp only [run,dite_eq_left valid];exact valid.choose_spec
    have eq (u : Tagged×ExecutedSearch) (m : u∈ls) : run u.1=u.2 := by
      have present := real u.1 (List.mem_toFinset.mpr (List.mem_map_of_mem m))
      exact congrArg Prod.snd (List.inj_on_of_nodup_map nodup present m rfl)
    have props (z : Tagged) (m : z∈Z) := cert _ (real z m)
    have budget := general_search_budget ok legal shape gone cut oldGP newGP ex ex' P W.bank keys old new_ keep csp Z
      (fun _ m => (props _ m).1) run (fun _ m => (props _ m).2.1) (fun _ m => lg ▸ rg ▸ (props _ m).2.2.1)
      (fun _ m => (props _ m).2.2.2) gap extra
    have sum : (∑z∈Z,searchCost (run z).departed.length)=(ls.map charge).sum := by
      rw [List.sum_toFinset _ nodup,List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun u m => by simp [eq u m,charge]))
    rwa [sum] at budget
  · have nil_ : ls=[] := by cases ls with | nil => rfl | cons a as => exact (any ⟨a.2⟩).elim
    have gnil : gap=none := by cases gap with | none => rfl | some a => exact (any ⟨a⟩).elim
    have ledger := settle_departures legal ex' keep csp ∅ (by simp)
    simp only [Finset.card_empty,Nat.add_zero] at ledger
    have quota : bridgePotential J new_ csp≤bridgePotential I old csp+fresh.length*(csp+4)+16 := by omega
    rw [nil_,gnil];simp only [List.map_nil,List.sum_nil,gapTime,Option.map_none,Option.getD_none,zero_add]
    exact (Nat.mul_le_mul_right _ quota).trans (Nat.le_add_left ..)

theorem replacement_budget (ok : I.Legal) (legal : LegalReplace I d v.old fresh) (shape : v.Valid V T)
    (gone : v.old∉(J).points) (cut : I.visible=pre++v.old::post) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive J) (W : Context) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (P : SeedPacket V S v.old) (keys : ∀g,savedPairs (W.bank g)=P.pairs v d g)
    (old new_ : Finset Point) (keep : PreservesSelections I J old new_) (csp : ℕ)
    {h₀ h₁ h₂ h₃ : Storage} {qs : List Ticket} {fs rs : List (Option ExecutedSearch)} {gap : Option ExecutedSearch}
    (once : (qs.map Ticket.tagged).Nodup) (allowed : ∀q∈qs,q.tagged∈requests I J v.old)
    {now} (current : Correct J now)
    (runs : History W J h₀ h₁ qs fs) (rays : Results W I J v.old now h₁ h₂ allRays rs) (last : GapResult W I J post h₂ h₃ gap) :
    replacementTime W.link fs rs gap+bridgePotential J new_ csp*potentialScale≤
      fixedCost W.link+(2*fresh.length+20)*perTicket W.link+(2*fresh.length+21)*searchCost 0+
        (bridgePotential I old csp+fresh.length*(csp+4)+16)*potentialScale := by
  obtain ⟨len,ls,distinct,cost,cert⟩ := all_charges runs rays current once allowed
  have moves := charged W lg rg ok legal shape gone cut oldGP newGP ex ex' P keys old new_ keep csp ls distinct cert gap
    (fun e m => ⟨(last.1 e m).2.1,(last.1 e m).2.2.1⟩)
  rw [cost] at moves
  have sub : (qs.map Ticket.tagged).toFinset⊆requests I J v.old := by
    intro z m;obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m);exact allowed q mq
  have cap := (Finset.card_le_card sub).trans (requests_card ok legal oldGP newGP ex ex')
  rw [List.toFinset_card_of_nodup once,List.length_map,←len] at cap
  have overhead := (tick_budget W.link fs).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _)
  unfold replacementTime time fixedCost;omega

end DCH.Merger.Physical.BridgeCode.RepairBatch
