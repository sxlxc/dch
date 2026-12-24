module

public import DCH.JoinDelete.ExtractorChecked
public import DCH.JoinDelete.RootAmortized
import Mathlib.Tactic

/-! The checked proper fork serves three native callers: public deletion,
the parent merger's child call, and recursive extraction with a suppressed
output packet. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open ExtractorMove (Mem)
open scoped Classical

def PaidEntry (P : Routine 16 9) (send : Bool) (ops : Operations σ) (f : Form) (live : Point→Bool)
    (d : Directory) (logical : σ→Inputs→LocatorTable→Prop) (φ : σ→ℕ) (C cap : ℕ)
    (h : Storage) (a : TraversalState σ) (p : Point) (node slot : ℕ) (forest : Storage→TraversalState σ→Prop) :=
  ∀ m : Mem,m.heap=h → m.size≤cap → m.reg 0=.ptr (d.base p) → m.reg 1=.ptr node → m.reg 2=.ptr slot →
    ∃ n b,P.Runs m n (clock b-clock a) cap ∧ clock a≤clock b ∧ Paid ops live f logical φ C a p b (newlyVisible a.store b.store) ∧
      (send=true → Packet d n.heap (newlyVisible a.store b.store) (n.reg 0)) ∧ n.reg 2=.ptr slot ∧
      Detached d n.heap p slot ∧ forest n.heap b ∧ n.reg 12=.ptr node

theorem proper_entry {σ Q M R} {ops : Operations σ} {d live resident cap logical φ C}
    (spec : Spec ops logical φ C) (native : Replace M ops d resident cap) (create_ : CreateRefinement ops resident)
    (send : Bool) (l : Form) {h side c sibling time units cache loc v node childNode below dir pre post tag}
    (forest : Storage→TraversalState σ→Prop)
    (entry : ∀ m : Mem,m.heap=h → m.size≤cap → m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node → m.reg 2=.ptr v.addr →
      Site Q (Paid ops live l logical φ C) (Paid ops live .leaf logical φ C) d live resident cap m
        side c sibling time units cache loc v node childNode below dir pre post tag)
    (reopen : ∀ b k,Replaced resident d side sibling dir node pre post v ⟨forkAt side c sibling cache loc,time,units⟩ b k →
      forest (setField (setField k node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ k z b,Extends k z → forest k b → forest z b)
    (opened : OpenSites Q (Paid ops live l logical φ C) (Paid ops live .leaf logical φ C) d live resident forest cap node pre post v)
    (gateSite : OpenCheck R (Paid ops live l logical φ C) live d send ops resident forest node cap v (c.store∪sibling.store))
    (room : send=true → ∀ (k : Mem) b,forest k.heap b → Active d node pre post v k.heap b → k.size≤cap →
      k.size+(newlyVisible (c.store∪sibling.store) b.store).length≤cap)
    (meaning : ∀ k b,forest k b → b.tree.Valid logical ∧ (Form.branch true l .leaf).Fits false b.tree)
    (valid : (forkAt side c sibling cache loc).Valid logical)
    (fit : (Form.branch true l .leaf).Fits false (forkAt side c sibling cache loc)) :
    PaidEntry (checked send Q M (active R)) send ops (.branch true l .leaf) live d logical φ C cap h
      ⟨forkAt side c sibling cache loc,time,units⟩ v.point node v.addr forest := by
  intro m heap size base root slot
  exact checked_paid spec native create_ send l (entry m heap size base root slot) forest reopen extend_ opened gateSite room meaning valid fit

theorem PaidEntry.root_frame {P} {ops : Operations σ} {f live d logical φ C cap h a p node slot forest}
    (entry : PaidEntry P true ops f (markBit live p) d logical φ C cap h a p node slot forest) :
    RootDelete.RootFrame P ops f live d a p h node slot cap
      (fun k b L => forest k b ∧ RootDelete.Charge f logical φ C live a p b L) := by
  intro m heap size base root ptr_
  obtain ⟨n,b,go,mon,⟨trace,done_⟩,packet,ret,detached,stored,_⟩ := entry m heap size base root ptr_
  exact ⟨n,b,go,trace,done_.clean.removal,done_.clean.survivors,packet rfl,ret,detached,stored,mon,done_⟩

theorem PaidEntry.root {P} {ops : Operations σ} {f live d logical φ C cap h a p node slot forest}
    (entry : PaidEntry P true ops f (markBit live p) d logical φ C cap h a p node slot forest) :
    RootDelete.RootCall P ops f live d a p h node slot cap (RootDelete.Charge f logical φ C live a p) := by
  intro m heap size base root ptr_
  obtain ⟨n,b,go,mon,⟨trace,done_⟩,packet,ret,detached,_⟩ := entry m heap size base root ptr_
  exact ⟨n,b,go,trace,done_.clean.removal,done_.clean.survivors,packet rfl,ret,detached,mon,done_⟩

theorem PaidEntry.descent {P} {ops : Operations σ} {f live d logical φ C cap h a p node slot forest resident above dir cache I loc}
    (entry : PaidEntry P true ops f live d logical φ C cap h a p node slot forest)
    (return_ : ∀ k b,forest k b → ReturnSite resident k p slot above dir cache I loc) :
    Descent P (Paid ops live f logical φ C) d live resident cap h a p node slot above dir cache I loc := by
  intro m heap base root ptr_ _ size
  obtain ⟨n,b,go,mon,paid,packet,ret,detached,stored,_⟩ := entry m heap size base root ptr_
  obtain ⟨up,locator,header,state⟩ := return_ _ _ stored
  exact ⟨n,b,go,mon,paid,paid.2.clean.removal,packet rfl,ret,up,locator,header,detached,state⟩

theorem PaidEntry.inPlace {P} {ops : Operations σ} {f live d logical φ C cap h a p node slot forest}
    (entry : PaidEntry P false ops f live d logical φ C cap h a p node slot forest) :
    ExtractorMove.InPlace P (Paid ops live f logical φ C) live d cap node slot h a p forest := by
  intro m heap size base root ptr_
  obtain ⟨n,b,go,mon,paid,_,ret,detached,stored,_⟩ := entry m heap size base root ptr_
  exact ⟨n,b,go,mon,paid,paid.2.clean.removal,ret,detached,stored⟩

end DCH.JoinDelete.Physical.ExtractorGate
