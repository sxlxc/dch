module
public import DCH.Unified.Merger.ColumnRay.GuardSlot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def westSlots (p : Loc → Bool) (g : Slots) :=
  Slots.mk (keepL p g.a) (keepL p g.b) (keepL p g.c) (keepL p g.d)
def eastSlots (p : Loc → Bool) (g : Slots) :=
  Slots.mk (keepR p g.a) (keepR p g.b) (keepR p g.c) (keepR p g.d)
def portsL (g : Slots) (s : StoreCol) :=
  g.read (bankRegs s 16) (bankRegs s 17) (bankRegs s 18) (bankRegs s 19)
def portsR (g : Slots) (s : StoreCol) :=
  g.read (bankRegs s 20) (bankRegs s 21) (bankRegs s 22) (bankRegs s 23)
def guards (w : Bool) : Program := .seq (port 27) (route w 16 20)
  (.seq (port 27) (route w 17 21) (.seq (port 27) (route w 18 22) (route w 19 23)))

structure GuardState (q : Query) (f : Rows) (s : StoreCol) : Prop where
  nil : bankRegs s 26 = .nil
  args : q.loaded s
  sub : CertRefine.Seed.Contains f s.heap

variable {q : Query} {f : Rows} {s t : StoreCol} {g : Slots}

theorem GuardState.move (h : GuardState q f s) {i j : Fin 32} (hi : 16 ≤ i.val ∧ i.val ≤ 23)
    (hj : 16 ≤ j.val ∧ j.val ≤ 23) (hp : t.heap = s.heap)
    (keep : ∀ k, k ≠ i → k ≠ j → bankRegs t k = bankRegs s k) : GuardState q f t := by
  refine ⟨(keep 26 (by omega) (by omega)).trans h.nil,?_,by rw [hp];exact h.sub⟩
  unfold Query.loaded
  simp (disch := omega) only [keep];exact h.args

theorem guards_runs (w : Bool) (h : GuardState q f s) (rd : portsL g s) (ready : q.ready f)
    (loc : ∀ v ∈ g.left ++ g.right, Locator f v) :
    ∃ t, (guards w).Runs s t (4*cmpFee w+39) s.size ∧ t.heap = s.heap ∧
      portsL (westSlots (test w q) g) t ∧ portsR (eastSlots (test w q) g) t ∧
      ∀ i : Fin 32, i.val < 16 ∨ 23 < i.val → bankRegs t i = bankRegs s i := by
  obtain ⟨a,b,c,d⟩ := rd
  obtain ⟨u,one,hu,a1,a2,ka⟩ := route_runs (j:=20) w (by decide) a
    (fun v m => loc v (by simp at m; simp [Slots.left,m])) h.nil h.args ready h.sub
  have ha := h.move (by decide) (by decide) hu ka
  obtain ⟨v,two,hv,b1,b2,kb⟩ := route_runs (j:=21) w (by decide)
    ((ka 17 (by decide) (by decide)).trans b)
    (fun z m => loc z (by simp at m; simp [Slots.left,m])) ha.nil ha.args ready ha.sub
  have hb := ha.move (by decide) (by decide) hv kb
  obtain ⟨y,three,hy,c1,c2,kc⟩ := route_runs (j:=22) w (by decide)
    ((kb 18 (by decide) (by decide)).trans ((ka 18 (by decide) (by decide)).trans c))
    (fun z m => loc z (by simp at m; simp [Slots.right,m])) hb.nil hb.args ready hb.sub
  have hc := hb.move (by decide) (by decide) hy kc
  obtain ⟨t,four,ht,d1,d2,kd⟩ := route_runs (j:=23) w (by decide)
    ((kc 19 (by decide) (by decide)).trans ((kb 19 (by decide) (by decide)).trans
      ((ka 19 (by decide) (by decide)).trans d)))
    (fun z m => loc z (by simp at m; simp [Slots.right,m])) hc.nil hc.args ready hc.sub
  have run := Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two
    (Routine.seq_runs (port 27) three four))
  refine ⟨_,run.mono (by omega) (by simp [Store.size,hy,hv,hu]),
    ht.trans (hy.trans (hv.trans hu)),?_,?_,?_⟩
  · simp (disch := decide) only [portsL,Slots.read,westSlots,kd,kc,kb]
    exact ⟨a1,b1,c1,d1⟩
  · simp (disch := decide) only [portsR,Slots.read,eastSlots,kd,kc,kb]
    exact ⟨a2,b2,c2,d2⟩
  intro i hi
  simp (disch := omega) only [kd,kc,kb,ka]

end DCH.Unified.Merger.ColumnRay.Exact
