module

public import DCH.Unified.Merger.MergerCharges.Full


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open MergerBands Update
variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

private theorem reserve_bound {m d z k n l c f v x y : ℕ}
    (base : 1 + l ≤ n) (vol : v + 3*y ≤ 3 * (x+f*n) + 960*l + 364 + 840*z)
    (tapes : m ≤ k * (3*v + 6*n)) (moves : d ≤ 3 * (l + c + z) + 8) :
    m + d + 9*k*y ≤ coverCost k f c * n + chargeCost k * z + 9*k*x := by
  have h := Nat.mul_le_mul_left k (show 3*v + 6*n + 9*y ≤
    (3 * (3*f + 1324) + 6) * n + 2520*z + 9*x by simp only [Nat.add_mul, Nat.mul_assoc]; omega)
  have s := Nat.mul_le_mul_left c (show 1 ≤ n by omega)
  rw [Nat.mul_one] at s
  unfold coverCost chargeCost
  rw [Nat.mul_add k _ (9*y), Nat.mul_add k _ (9*x), Nat.mul_add k _ (2520*z),
    ← Nat.mul_assoc k _ n, ← Nat.mul_assoc k 2520, Nat.mul_comm k 2520,
    ← Nat.mul_assoc k 9, ← Nat.mul_assoc k 9, Nat.mul_comm k 9] at h
  rw [Nat.add_mul _ 11, Nat.add_mul _ (3*c), Nat.mul_assoc 3 c, Nat.add_mul (2520*k) 3 z]
  omega

variable {e : Update.Edit} {q : Query} {s h} {r : SearchResult}
    {w : Renew.Window} {reserve reserve' trees fee work k overhead : ℕ}

/-- A long scan can also draw on the old archive energy. Retain the
new energy at the identical price, so only the entry fee must be local.
No positivity or monotonicity of the energy difference is required. -/
theorem full_replace_archive {a b : Finset Point} {u : Publication}
    {limit energy entryFee f c other : ℕ} (legal : I.Legal) (edit : LegalReplace I side p L)
    (passes : Passes (I.side (!side)).toFinset (I.side side).toFinset
      ((J).side side).toFinset a b limit u)
    (entry : limit ≤ energy + 7 * directional (I.side (!side)).toFinset (I.side side).toFinset a +
      directional (I.side side).toFinset (I.side (!side)).toFinset b + entryFee)
    (locality : entryFee ≤ f * (N))
    (prev : old = project (I.side (!side)).toFinset (I.side side).toFinset a b)
    (next : new = project (I.side (!side)).toFinset ((J).side side).toFinset u.forward u.reverse)
    (data : Tapes w u (N) k) (search : SearchMatch I J L old new r c)
    (found : Found e q h s r) (patch : e.patch.length ≤ L.length+2)
    (split : TreeBill reserve reserve' trees fee)
    (rest : other + fee ≤ overhead * ((N) + (w.size + r.departures.length)))
    (clock : work ≤ other + Update.cost e r w + (38*(I.report J).length+23) + trees) :
    let price := surcharge overhead (chargeCost k)
    work + (priced price J new reserve' + totalRate overhead * (9*k*u.energy)) ≤
      priced price I old reserve + totalRate overhead * (9*k*energy) +
      replaceRate overhead (coverCost k f c) price * (N) := by
  have vol := passes.volume_energy legal edit entry prev next
  have budget := reserve_bound (n:=N) (f:=f) (l:=L.length) (x:=energy) (y:=u.energy)
    (by omega) (vol.trans (by omega)) data.size search.bound
  have keep : PreservesSelections I J old new := by
    rw [prev,next]
    exact passes.preserves legal edit
  intro price
  exact full_replace_with_reserve (A:=drops I J L old new false) (B:=drops I J L old new true)
    (extra:=price) legal edit keep drops_charges drops_charges budget found patch split rest clock
    (by unfold price surcharge; omega) rfl rfl

end DCH.Unified.Merger.MergerCharges
