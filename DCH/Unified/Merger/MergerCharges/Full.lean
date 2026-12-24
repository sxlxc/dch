module

public import DCH.Unified.Merger.MergerCharges.Cover
public import DCH.Unified.Merger.MergerCharges.Scaled


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open MergerBands Update
variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

variable {A B : Finset Point} {e : Update.Edit} {q : Query} {s h} {r : SearchResult}
    {w : Renew.Window} {reserve reserve' trees fee work extra k m overhead phi phi' : ℕ}

/-- The ten additional ticks reconcile Update.bill with Report.routine_runs.
The remaining overhead includes the splice, other probes, re-establishment,
release and sequencing. Tree fees are measured after telescoping. -/
def totalRate (overhead : ℕ) := Update.rate factor + 10 + overhead

def replaceRate (overhead k extra : ℕ) :=
  totalRate overhead * (1+k) + 81 * (unitPrice+extra)

def surcharge (overhead m : ℕ) := totalRate overhead * m - unitPrice

private theorem combine {n l u b t x y a c f w : ℕ}
    (base : 1 ≤ n) (bill : u + 1 + (38*l+12) + y ≤ x + a*n)
    (rest : b + f ≤ c*n) (work : w ≤ b + u + (38*l+23) + t) :
    w + y + f ≤ x + (a+10+c)*n + t := by
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- Master telescope for the measured Apply, FindBridge, Renew and Report
clocks and any number of open or closed tree calls. The caller can use
extra = 0 for the original potential or surcharge overhead m for arbitrary
linear coefficients. -/
theorem full_replace_with_reserve {aux aux' : ℕ}
    (legal : I.Legal) (edit : LegalReplace I side p L)
    (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (cover : w.size + r.departures.length + aux' ≤ k * (N) + m * (A.card+B.card) + aux)
    (found : Found e q h s r) (patch : e.patch.length ≤ L.length+2)
    (split : TreeBill reserve reserve' trees fee) {other : ℕ}
    (rest : other + fee ≤ overhead * ((N) + (w.size + r.departures.length)))
    (clock : work ≤ other + Update.cost e r w + (38*(I.report J).length+23) + trees)
    (room : totalRate overhead * m ≤ unitPrice + extra)
    (before : phi = priced extra I old reserve) (after_ : phi' = priced extra J new reserve') :
    work + (phi' + totalRate overhead * aux') ≤ phi + totalRate overhead * aux + replaceRate overhead k extra * (N) := by
  have bill := Update.paid factor w legal edit found patch keep
  dsimp only at bill
  rw [Nat.add_assoc (N) w.size] at bill
  have localBill := combine (n:=(N)+(w.size + r.departures.length)) (by omega)
    bill rest clock
  have h := Nat.mul_le_mul_left (totalRate overhead) (Nat.add_le_add_left cover (N))
  rw [← Nat.add_assoc (N) (w.size+_), ← Nat.add_assoc (N) _ aux,
    ← Nat.add_assoc (N) (k*_),
    show (N) + k * (N) = (1+k) * (N) by rw [Nat.add_mul, Nat.one_mul],
    Nat.mul_add _ _ aux', Nat.mul_add _ _ aux, Nat.mul_add _ _ (m*_),
    ← Nat.mul_assoc _ (1+k), ← Nat.mul_assoc _ m] at h
  have drop := Ledger.pay edit keep left right
  have gain := Nat.mul_le_mul_left (unitPrice+extra)
    (show credit J new factor + (A.card+B.card) ≤ credit I old factor + 81*(N) by omega)
  have price := Nat.mul_le_mul_right (A.card+B.card) room
  rw [Nat.mul_add,Nat.mul_add (unitPrice+extra) (credit I old factor),
    ← Nat.mul_assoc (unitPrice+extra) 81,Nat.mul_comm (unitPrice+extra) 81,
    Nat.add_mul unitPrice extra (credit J new factor),Nat.add_mul unitPrice extra (credit I old factor)] at gain
  rw [before,after_,priced,priced,potential,potential,replaceRate,
    Nat.add_mul (totalRate overhead * (1+k)), Nat.add_mul 1 unitPrice,
    Nat.add_mul 1 unitPrice, Nat.one_mul, Nat.one_mul]
  unfold TreeBill at split
  change work + credit J new factor + fee ≤ credit I old factor +
    totalRate overhead * ((N) + (w.size+r.departures.length)) + trees at localBill
  omega

/-- The physical clock when all archive work is covered by packet,
report and occurrence charges. -/
theorem full_replace_potential_bound
    (legal : I.Legal) (edit : LegalReplace I side p L)
    (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (cover : w.size + r.departures.length ≤ k * (N) + m * (A.card+B.card))
    (found : Found e q h s r) (patch : e.patch.length ≤ L.length+2)
    (split : TreeBill reserve reserve' trees fee) {other : ℕ}
    (rest : other + fee ≤ overhead * ((N) + (w.size + r.departures.length)))
    (clock : work ≤ other + Update.cost e r w + (38*(I.report J).length+23) + trees)
    (room : totalRate overhead * m ≤ unitPrice + extra)
    (before : phi = priced extra I old reserve) (after_ : phi' = priced extra J new reserve') :
    work + phi' ≤ phi + replaceRate overhead k extra * (N) := by
  simpa only [Nat.mul_zero,Nat.add_zero] using
    full_replace_with_reserve (aux:=0) (aux':=0) legal edit keep left right
      (k:=k) (m:=m) (w:=w) (r:=r) (by simpa only [Nat.add_zero] using cover)
      found patch split rest clock room before after_

/-- Direct application to a matched pair of passes. All price parameters
are independent of the input, and no lower bound on unitPrice is needed. -/
theorem full_replace_of_reestablish {a b : Finset Point} {u : Publication}
    {limit energy entryFee f c other : ℕ} (legal : I.Legal) (edit : LegalReplace I side p L)
    (passes : Passes (I.side (!side)).toFinset (I.side side).toFinset
      ((J).side side).toFinset a b limit u)
    (entry : limit ≤ energy + 7 * directional (I.side (!side)).toFinset (I.side side).toFinset a +
      directional (I.side side).toFinset (I.side (!side)).toFinset b + entryFee)
    (locality : energy - u.energy + entryFee ≤ f * (N))
    (prev : old = project (I.side (!side)).toFinset (I.side side).toFinset a b)
    (next : new = project (I.side (!side)).toFinset ((J).side side).toFinset u.forward u.reverse)
    (data : Tapes w u (N) k) (search : SearchMatch I J L old new r c)
    (found : Found e q h s r) (patch : e.patch.length ≤ L.length+2)
    (split : TreeBill reserve reserve' trees fee)
    (rest : other + fee ≤ overhead * ((N) + (w.size + r.departures.length)))
    (clock : work ≤ other + Update.cost e r w + (38*(I.report J).length+23) + trees) :
    let price := surcharge overhead (2 * chargeCost k)
    work + priced price J new reserve' ≤ priced price I old reserve +
      replaceRate overhead (coverCost k f c) price * (N) := by
  obtain ⟨A,B,left,right,_,keep,cover⟩ :=
    charges_of_reestablish legal edit passes entry locality prev next data search
  intro price
  exact full_replace_potential_bound legal edit keep left right cover found patch split rest clock
    (extra:=price) (by unfold price surcharge; omega) rfl rfl

end DCH.Unified.Merger.MergerCharges
