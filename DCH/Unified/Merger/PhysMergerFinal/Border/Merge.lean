module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Unseal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 810000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}



open PacketSite SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
variable {x : SiteData} {a f : Heap} {u y : ArchivePath.State}
  {c : ProtectedColoring x.entries.length}


open DisjointCoreCreate.Payload (Path entry key)
open FingerTree24Mut (Step)
open CertRefine
variable {vs : List Loc} {b : Heap} {left right : Bool} {w : SiteData} {r : ℝ}


def merge (left right : Bool) : Routine 124 10 := .seq 8 (unwrapPair left right) joinMiddle

def allowanceRate := (treeRate + rate_sp*78) + (81 + rate_sp*(2*(K_step*8)))

def increase (x : SiteData) := {x with splitterPhi := x.splitterPhi + K_step*8}

theorem pay_merge {root : Word} {phi cost : ℕ} {g : Heap}
    (fee : cost+phi ≤ x.splitterPhi + w.splitterPhi + 2*(K_step*8) +
      (fastSplitter.C+78)*(1+vs.length)) :
    81 + cost + siteReserve (combined x w vs r root phi g) ≤
      siteReserve x + siteReserve w + allowanceRate*(1+vs.length) := by
  have acc : cost+phi ≤ (increase x).splitterPhi + (increase w).splitterPhi +
      (fastSplitter.C+78)*(1+vs.length) := by unfold increase;dsimp;omega
  have charge := join_payment (r:=r) (root:=root) (g:=g) acc
  have extra := Nat.mul_le_mul_left (81 + rate_sp*(2*(K_step*8)))
      (show 1 ≤ 1+vs.length by omega)
  rw [Nat.mul_one] at extra
  rw [allowanceRate,Nat.add_mul (treeRate + rate_sp*78)]
  rw [Nat.mul_left_comm rate_sp 2] at extra ⊢
  simp only [increase,siteReserve,combined,Nat.mul_add rate_sp x.splitterPhi,Nat.mul_add rate_sp w.splitterPhi] at charge
  simp only [siteReserve,combined]
  omega

def Joined (x w : SiteData) (vs : List Loc) (z : SiteData) :=
  ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage ∧
    c.redEnd.val = x.entries.length+vs.length ∧ c.beforeBlue.val = x.entries.length ∧
    z.entries.length = x.entries.length+vs.length+w.entries.length

theorem matched {root : Word} {phi : ℕ} {g : Heap}
    (len : x.keys.length = x.inner.length)
    (tree : fastSplitter.closed root _ (SplitterIO.joined x.entries (vs.map (entry r)) w.entries)
      phi g) :
    Joined x w vs (combined x w vs r root phi g) := by
  unfold Joined
  rw [combined_entries x w vs r root phi g len]
  exact ⟨_,tree,by simp [SplitterIO.joined],rfl,by simp [Nat.add_assoc]⟩

def mergePeak (u : ArchivePath.State) (x w : SiteData) (vs : List Loc) (f : Heap) :=
  max (u.size+vs.length)
    (f.keys.card + fastSplitter.C*(1+x.entries.length+vs.length+w.entries.length))

theorem merge_runs (L : HasEdge left x) (R : HasEdge right w)
    (sp : Split u.heap x.storage (w.storage ∪ f)) (apart : w.storage.Disjoint f)
    (lo : u.reg 0 = x.handle) (hi : u.reg 32 = w.handle)
    (path : Path f (u.reg 34) (u.reg 33) vs) (rad : u.reg 35 = .scalar r)
    (len : x.keys.length = x.inner.length)
    (ord : ((x.entries ++ vs.map (entry r) ++ w.entries).map Prod.fst).Pairwise (· < ·)) :
    ∃ y phi g cost, (merge left right).Runs u y cost (mergePeak u x w vs f) ∧
      let z := combined x w vs r (y.reg 0) phi g
      Split y.heap g f ∧ Joined x w vs z ∧
      cost + siteReserve z ≤ siteReserve x + siteReserve w + allowanceRate*(1+vs.length) := by
  obtain ⟨t,go,prep⟩ := unwrapPair_runs L R sp apart lo hi
  obtain ⟨a,b,m,n,sp',ab,l,r',credit⟩ := prep.trees
  have rd : Path t.heap (t.reg 1) (t.reg 0) vs := by
    rw [prep.ptr,prep.end_]
    exact path.mono (by intro i row lk;rw [sp'.eq];exact TieBookWrapper.rightRead sp'.sep lk)
  obtain ⟨y,g,phi,cost,call,part,closed,fee⟩ :=
    joinMiddle_runs rd (prep.radius.trans rad) l r' sp' ab ord
  refine ⟨y,phi,g,_,(Routine.seq_runs 8 go call).mono le_rfl ?_,part,matched len closed,
    pay_merge (fee.trans (Nat.add_le_add_right credit _))⟩
  unfold mergePeak
  have := go.output_size
  omega

end DCH.Unified.Merger.PhysMergerFinal.Border
