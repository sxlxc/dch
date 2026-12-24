module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Corridor
import Mathlib.Tactic

/-! The tree is built, used and reclaimed once per stationary job.
The physical work remaining outside the ordinary decoder ledger is
linear in the length of the guard interval and the number of pivots. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


variable {r₀ : Scratch} {input : Triple} {events : List Event} {W : EdgeWindows S (discretize T H)}
  {B : ℕ} {pre : List Loc}

open Decode (Op Forest Inventory link)


def extraRate := Build.rate + 3 * Exact.seekFee true + 2 * rate + 90

private theorem allowance {N B size k work bill pivots : ℕ}
    (len : N+1 ≤ B) (small : size ≤ 2*(N+1))
    (cost : work ≤ k + rate*(1+2*pivots) + 3*Exact.seekFee true*(N+1) + 1)
    (paid : k ≤ bill) :
    3 + 1 + (Build.rate*(1+N)+1+(5+1+(work+1+(22*size+15)))) ≤
      bill + extraRate * (1+B+pivots) := by
  unfold extraRate
  have e := Nat.mul_le_mul_left (3*Exact.seekFee true) len
  have f := Nat.mul_le_mul_left Build.rate len
  ring_nf at cost e f ⊢
  omega

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
theorem indexed_runs (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (start : ScanFrame base input [j] [] events) (room : Space m [j] [])
    (cap : peak base m + 10 * probes [j] + 10 + 2*B ≤ limit) (inc : Seed.Contains h base)
    (prep : PreparedJobs x sd τ [j]) (active : PresentJobs x sd τ h (primaryState input) [j])
    (search : Bool → Update.Query)
    (head : input.reg (primary (slot (Emit.source 3))) = headE events)
    (available : Available x sd h τ input.heap j B) (W : EdgeWindows S (discretize T H))
    (z : Aux) (r₀ : Scratch) :
    ∃ out z' r' ys fresh rs os batch entries k,
      indexed.Runs (state input z r₀) (state out z' r')
        (k + extraRate * (1+B+decisions rs)) limit ∧
      z' 0 = z 0 ∧ out.reg (primary (slot (arg 9))) = .nil ∧
      Contact.Log out.heap (fresh ++ events) ∧
      out.reg (primary (slot (Emit.source 3))) = headE (fresh ++ events) ∧
      Forest τ W [j] os rs ∧ Emissions τ events (fresh ++ events) rs ∧
      FrontRows τ [] ys rs ∧ Inventory x sd h base (link input) out fresh batch os ys ∧
      os.length = 1 + 2*decisions rs ∧
      ((entries : List (PhaseEvent S T H × Point)).map Prod.fst : Multiset _) = reportEvents rs ∧
      entries.length = decisions rs ∧ (∀ p ∈ entries, Nearest p) ∧
      Mixed.Segment [j.z] ys (sliceUnits (entries.map measured).sum) (decisions rs) k ∧ Carries x sd [j] ys := by
  obtain ⟨pre,b,co,left,right,cover,len⟩ := available
  have here : j.z.addr ∈ input.heap :=
    (start.region.domain _).mpr (.inl (by simp [footprint,site_parts]))
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp here
  have sub : Seed.Contains h input.heap := fun _ _ rd => start.region.keep _ _ (inc _ _ rd)
  have sz : input.size + 2*(1+pre.length)+1 ≤ limit := by
    obtain ⟨⟨s,a,b,bot,rfl,lay⟩,_⟩ := start
    have := room.size lay
    change s.size + _ + _ ≤ _
    unfold peak at cap
    omega
  have ptr : input.reg (primary (port 0)) = .ptr j.z.addr := by
    obtain ⟨⟨s,a,b,bot,rfl,lay⟩,_⟩ := start
    rw [packScan.get];exact lay.2.2.2.2.1
  obtain ⟨r,read,west,east⟩ := openIndex_runs (z:=z) (r₀:=r₀) ptr lk
  simp only [field,lk] at left right
  obtain ⟨t,xs,q,o,build,rep,lab⟩ := Build.build_runs (s:=⟨r,input.heap⟩)
    (co.route sub) (west.trans left) (east.trans right)
  obtain ⟨idx,leads,small⟩ := co.build (z:=z) sub rep lab
  obtain ⟨start',active',sep⟩ := putIndex start active (show TieBookWrapper.Split t.heap o input.heap from
    ⟨rep.heap,rep.disj⟩)
  have bound : peak (o ∪ base) m + 10 * probes [j] + 10 ≤ limit := by
    unfold peak at cap ⊢
    rw [FingerTree24Mut.rows_union_card sep]
    omega
  have inside : Seed.Contains h (o ∪ base) := fun _ _ lk => TieBookWrapper.rightRead sep (inc _ _ lk)
  have tree : Seed.Contains o (o ∪ base) := fun _ _ lk => TieBookWrapper.leftRead lk
  have st : Managed (o ∪ base) (o ∪ base) xs (init z t.reg) [full (pre ++ [b])] :=
    .single leads (by simp [init])
  obtain ⟨out,z',ys,fresh,rs,ops,work,os,batch,total,run,keep,_,nil,lg,hd,hist,em,front_,trace,
    prices,count,_,priced,pay,inv,num,carry⟩ := loop (W:=W) data access start' room bound inside prep active'
      search head idx tree start'.2.2 st (.cons cover .nil) []
  rw [List.append_nil] at front_ trace
  rw [List.length_singleton] at count
  obtain ⟨g,part,final,log⟩ := removeIndex inv start.2.2 lg sep
  obtain ⟨r',bodyRun⟩ := execute_runs z (build.mono le_rfl sz) rep run part
  let k := (ops.map Prod.fst).sum + total + 8*ops.length + 1
  obtain ⟨entries,events',size,near,paid⟩ := ledger (work:=k) priced trace prices count rfl
  refine ⟨replace out g,z',r',ys,fresh,rs,os,batch,entries,k,?_,keep.trans (by simp +decide [init]),nil,
    log,hd,hist,em,front_,final,num.trans count,events',size,near,paid,carry⟩
  refine (Routine.seq_runs _ read bodyRun).mono ?_ (max_le (by omega) le_rfl)
  apply allowance (k:=(ops.map Prod.fst).sum+total) len small _ (by unfold k;omega)
  have out_ := Span.pay_le (full (pre ++ [b]))
  simp only [potential,List.map_singleton,List.sum_singleton,count] at pay
  apply pay.trans
  have nonbig : (full (pre ++ [b])).width ≤ pre.length+1 := by
    simp [Span.width,full]
    omega
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (out_.trans (Nat.mul_le_mul_left _ nonbig)) _) _

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
