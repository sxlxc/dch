module

public import DCH.JoinDelete.PaidFork
import Mathlib.Tactic

/-! Convert the counters of this particular checked execution into an
amortized bound for the native public entry, including marking, reporting,
flag publication, and reclamation. The potential is nonnegative. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.RootDelete
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open ExtractorMove (Mem)
open scoped Classical

def potential (φ : σ→ℕ) (C : ℕ) (live : Point→Bool) (s : TraversalState σ) : ℤ :=
  s.tree.potential φ + ((C:ℤ)+unitCost)*s.tree.totalCredit live

theorem potential_nonneg (φ : σ→ℕ) (C : ℕ) (live : Point→Bool) (s : TraversalState σ) :
    0≤potential φ C live s := by
  have := Node.credit_nonneg live s.tree
  have := Node.internalCredit_nonneg live s.tree
  unfold potential Node.totalCredit
  positivity

def Charge (f : Form) (logical : σ→Inputs→LocatorTable→Prop) (φ : σ→ℕ) (C : ℕ) (live : Point→Bool)
    (a : TraversalState σ) (p : Point) (b : TraversalState σ) (L : List Point) :=
  clock a≤clock b ∧ Finished f logical φ C (markBit live p) a p b L

theorem mark_potential {logical : σ→Inputs→LocatorTable→Prop} (φ : σ→ℕ) (C : ℕ) (live : Point→Bool)
    (s : TraversalState σ) (valid : s.tree.Valid logical) (p : Point) (member : p∈livePoints s live) :
    potential φ C (markBit live p) s ≤ potential φ C live s + 4*((C:ℤ)+unitCost) := by
  obtain ⟨stored,on_⟩ := Finset.mem_filter.mp member
  have increase := mark_bound logical s.tree valid live p on_
  change p∈s.tree.store at stored
  rw [ite_eq_left stored] at increase
  have internal := internalCredit_mark s.tree live on_
  have total : s.tree.totalCredit (markBit live p)≤s.tree.totalCredit live+4 := by unfold Node.totalCredit;omega
  have weight := mul_le_mul_of_nonneg_left total (by positivity : (0 : ℤ)≤C+unitCost)
  unfold potential
  linarith

theorem finished_cost {φ : σ→ℕ} {C f logical live} {a b : TraversalState σ} {p L}
    (mon : clock a≤clock b) (finished : Finished f logical φ C live a p b L) :
    ((clock b-clock a : ℕ):ℤ)+5*L.length+potential φ C live b≤potential φ C live a := by
  have budget : (b.mergerTime:ℤ)+b.tree.potential φ+(C:ℤ)*a.mergerUnits≤
      a.mergerTime+a.tree.potential φ+(C:ℤ)*b.mergerUnits := by exact_mod_cast finished.budget
  have ener := finished.energy
  unfold TraversalState.fullEnergy at ener
  have enough := removalUnits_ge f
  have energy : (b.mergerUnits:ℤ)+b.tree.totalCredit live+L.length≤a.mergerUnits+a.tree.totalCredit live := by omega
  have weighted := mul_le_mul_of_nonneg_left energy (by positivity : (0:ℤ)≤C+unitCost)
  have free : 5*(L.length:ℤ)≤((C:ℤ)+unitCost)*L.length :=
    mul_le_mul_of_nonneg_right (by simp only [unitCost,Nat.cast_ofNat];omega) (by positivity)
  rw [Nat.cast_sub mon]
  simp only [clock,unitCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,potential] at *
  linarith

/-- The only charged call below the dispatcher is the checked root on
the marked data. Its clock and its geometric credit appear together in
the receipt returned by that same run. -/
theorem erase_amortized {Q : Routine 16 9} {ops : Operations σ} {d f live logical φ C}
    (m : Mem) (a : TraversalState σ) (p : Point) (cap : ℕ) (root : RootLive a live)
    (valid : a.tree.Valid logical) (member : p∈livePoints a live) (size : m.size≤cap) (base : m.reg 0=.ptr (d.base p))
    (flag_ : FingerTree.Code.read m.heap (d.base p) 4=some (flag (d.base p) (decide (p∈UpperChain a.store))))
    (entry : p∈UpperChain a.store → ∃ node slot,
      FingerTree.Code.read (marked m.heap (d.base p)) (d.base p) 5=some (.ptr slot) ∧
      FingerTree.Code.read (marked m.heap (d.base p)) slot 2=some (.ptr node) ∧
      RootCall Q ops f live d a p (marked m.heap (d.base p)) node slot cap (Charge f logical φ C live a p)) :
    ∃ n b hit L time,(erase Q).Runs m n time cap ∧ PublicResult ops f live d a b p hit L n ∧
      (time:ℤ)+potential φ C (markBit live p) b≤potential φ C live a+4*((C:ℤ)+unitCost)+38 := by
  obtain ⟨n,b,hit,L,go,result,cert⟩ := erase_with_post m a p cap root size base flag_ (Charge f logical φ C live a p) entry
  refine ⟨n,b,hit,L,_,go,result,?_⟩
  have start := mark_potential φ C live a valid p member
  cases hit with
  | false =>
    obtain ⟨rfl,rfl⟩ := cert
    simp only [unitCost,Nat.cast_ofNat] at *
    simp;omega
  | true =>
    obtain ⟨mon,charged⟩ := cert
    have cost := finished_cost mon charged
    simp only [unitCost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at *
    omega

/-- Charge a physical ordinary root using just its strict children's
checked, paid calls and the local logical meaning of the resident forest. -/
theorem charged_ordinary_call {σ Q M} {ops : Operations σ} {d live rep cap logical φ C}
    (spec : Spec ops logical φ C) (native : Replace M ops d rep cap) (l r : Form)
    (h : Storage) (side : Bool) (c sibling : Node σ) (time units : ℕ) (cache : σ) (loc : LocatorTable)
    (v : Cell) (node childNode below dir : ℕ) (pre post : List Cell) (tag : Word) (forest : Storage→TraversalState σ→Prop)
    (entry : ∀ m : Mem, m.heap=h → m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node → m.reg 2=.ptr v.addr → m.size≤cap →
      Site Q (Paid ops (markBit live v.point) l logical φ C) (Paid ops (markBit live v.point) r logical φ C)
        d (markBit live v.point) rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (reopen : ∀ b k, Replaced rep d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ k z b, Extends k z → forest k b → forest z b)
    (opened : OpenSites Q (Paid ops (markBit live v.point) l logical φ C) (Paid ops (markBit live v.point) r logical φ C)
      d (markBit live v.point) rep forest cap node pre post v)
    (room : ∀ (k : Mem) b, forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap)
    (meaning : ∀ k b,forest k b → b.tree.Valid logical ∧ (Form.branch false l r).Fits false b.tree)
    (valid : (forkAt side c sibling cache loc).Valid logical)
    (fit : (Form.branch false l r).Fits false (forkAt side c sibling cache loc)) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    RootCall (checked Q M (resume Q M)) ops (.branch false l r) live d a v.point h node v.addr cap
      (Charge (.branch false l r) logical φ C live a v.point) := by
  dsimp only
  intro m heap size arg root slot
  obtain ⟨n,b,go,mon,⟨step,done_⟩,packet,pivot,_,detached⟩ := paid_fork_runs spec native l r
    (entry m heap arg root slot size) forest reopen extend_ opened room meaning valid fit
  exact ⟨n,b,go,step,done_.clean.removal,done_.clean.survivors,packet,pivot,detached,mon,done_⟩

end DCH.JoinDelete.Physical.RootDelete
