module

public import DCH.FingerTree.SearchMachine
import Mathlib.Tactic

/-! The fixed finger-search machine terminates on every represented target
key. The time bound uses the smaller of the distance from the starting
finger and the two distances to the extreme leaves. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.SearchMachine
open ReadCode Block PointerMachine
variable {ι : Type*} {t : Links ι ℝ} {addr : ι → ℕ} {mem : Mem}

abbrev segment (b : Stage) (r : Reg) (c : Stage) (s : Reg) (mem : Mem) (k : ℕ) :=
  Walk machine (state b r mem) (state c s mem) k

theorem compile {b c : Stage} {r s : Reg} {k : ℕ} (he : (blocks b).eval mem r = some (c,s))
    (ht : (blocks b).budget ≤ k) : segment b r c s mem k :=
  (compileEntry blocks 0 b c mem r s he).weaken ht

theorem probe_round (heap : Stored t addr mem) (key : ℝ) (f : Links.Fingers ι) (reg : Reg)
    (args : Args reg key) (fingers : FingersAt addr reg f) :
    ∃ fin, Args fin key ∧ match t.probe key f with
      | some u => segment 0 reg 4 fin mem 34 ∧ fin 3 = .ptr (addr u)
      | none => segment 0 reg 0 fin mem 34 ∧ FingersAt addr fin (t.parents f) := by
  obtain ⟨a,sa,ha⟩ := near_eval t addr mem heap f.finger 0 (by decide) 1 reg key args fingers.origin
  cases h0 : t.nearby f.finger key with
  | some u =>
    rw [h0] at ha
    have walk : segment 0 reg 4 a mem 34 := compile ha.1 (by decide)
    exact ⟨a,args.stable sa,by simpa [Links.probe,h0] using And.intro walk ha.2⟩
  | none =>
    rw [h0] at ha
    have w0 : segment 0 reg 1 a mem 10 := compile ha (by decide)
    obtain ⟨b,sb,hb⟩ := near_eval t addr mem heap f.left 1 (by decide) 2 a key
      (args.stable sa) (fingers.stable addr sa).left
    cases h1 : t.nearby f.left key with
    | some u =>
      rw [h1] at hb
      have w1 : segment 1 a 4 b mem 10 := compile hb.1 (by decide)
      have walk := (w0.then_ w1).weaken (by decide : 10+10 ≤ 34)
      exact ⟨b,args.stable (sa.trans sb),by simpa [Links.probe,h0,h1] using And.intro walk hb.2⟩
    | none =>
      rw [h1] at hb
      have w1 : segment 1 a 2 b mem 10 := compile hb (by decide)
      obtain ⟨c,sc,hc⟩ := near_eval t addr mem heap f.right 2 (by decide) 3 b key
        (args.stable (sa.trans sb)) (fingers.stable addr (sa.trans sb)).right
      have keep := (sa.trans sb).trans sc
      cases h2 : t.nearby f.right key with
      | some u =>
        rw [h2] at hc
        have w2 : segment 2 b 4 c mem 10 := compile hc.1 (by decide)
        have walk := ((w0.then_ w1).then_ w2).weaken (by decide : 10+10+10 ≤ 34)
        exact ⟨c,args.stable keep,by simpa [Links.probe,h0,h1,h2] using And.intro walk hc.2⟩
      | none =>
        rw [h2] at hc
        have w2 : segment 2 b 3 c mem 10 := compile hc (by decide)
        obtain ⟨d,hd,ad,fd⟩ := ascend_eval t addr mem heap f c key (args.stable keep) (fingers.stable addr keep)
        have w3 : segment 3 c 0 d mem 4 := compile hd (by decide)
        exact ⟨d,ad,by simpa [Links.probe,h0,h1,h2] using And.intro (((w0.then_ w1).then_ w2).then_ w3) fd⟩

theorem climb_walk (heap : Stored t addr mem) {L : Layout t} {key : ℝ} {y : ℕ} (h : L.Key key y)
    (fuel : ℕ) (f : Links.Fingers ι) (x d : ℕ) (reg : Reg) (args : Args reg key)
    (fingers : FingersAt addr reg f) (aligned : Links.Aligned t L f x d) (room : L.rootHeight < fuel+d) :
    let c := t.climb key fuel f
    ∃ fin, segment 0 reg 4 fin mem (34*c.2) ∧ Args fin key ∧ fin 3 = .ptr (addr c.1) := by
  induction fuel generalizing reg f d with
  | zero =>
    have := L.hbound f.finger
    rw [aligned.rootLevel] at this
    omega
  | succ fuel ih =>
    obtain ⟨r,ar,hr⟩ := probe_round heap key f reg args fingers
    cases hp : t.probe key f with
    | some u =>
      rw [hp] at hr
      exact ⟨r,by simpa [Links.climb,hp] using hr.1,ar,by simpa [Links.climb,hp] using hr.2⟩
    | none =>
      rw [hp] at hr
      have lt := (t.probe_miss h aligned hp).2
      obtain ⟨s,w,a,ptr⟩ := ih (t.parents f) (d+1) r ar hr.2 (aligned.ascend t lt) (by omega)
      exact ⟨s,by simpa [segment,Links.climb,hp,Nat.mul_add,Nat.add_comm] using hr.1.then_ w,a,
        by simpa [Links.climb,hp] using ptr⟩

theorem descend_walk (heap : Stored t addr mem) {L : Layout t} {key : ℝ} {y : ℕ} (h : L.Key key y)
    (fuel : ℕ) (u : ι) (reg : Reg) (args : Args reg key) (ptr : reg 3 = .ptr (addr u))
    (covered : L.Covers u y) (room : L.height u < fuel) :
    let c := t.descend key fuel u
    ∃ fin, segment 4 reg 5 fin mem (16*c.2) ∧ fin 3 = .ptr (addr c.1) := by
  induction fuel generalizing u reg with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨r,ar,hr⟩ := descend_eval t addr mem heap u reg key args ptr
    cases hc : t.children u with
    | none =>
      rw [hc] at hr
      have w : segment 4 reg 5 r mem 16 := compile hr.1 (by decide)
      exact ⟨r,by simpa [Links.descend,hc] using w,by simpa [Links.descend,hc] using hr.2⟩
    | some cs =>
      rw [hc] at hr
      have w : segment 4 reg 4 r mem 16 := compile hr.1 (by decide)
      obtain ⟨hh,hy⟩ := t.choose_spec h hc covered
      obtain ⟨s,ws,ps⟩ := ih (t.choose key cs) r ar hr.2 hy (by omega)
      exact ⟨s,by simpa [segment,Links.descend,hc,Nat.mul_add,Nat.add_comm] using w.then_ ws,
        by simpa [Links.descend,hc] using ps⟩

/-- On nine-field records and ten registers, search returns the real leaf in
register three. Every visited heap equals the initial heap. No fuel, height,
rank or computed address is supplied to the program. -/
theorem search_call (heap : Stored t addr mem) {L : Layout t} {key : ℝ} {x y : ℕ}
    (target : L.Key key y) {f : Links.Fingers ι} (aligned : Links.Aligned t L f x 0)
    (reg : Reg) (args : Args reg key) (fingers : FingersAt addr reg f) :
    ∃ leaf fin, ∃ c : machine.Call (state 0 reg mem) (state 5 fin mem),
      L.start leaf = y ∧ L.height leaf = 0 ∧ fin 3 = .ptr (addr leaf) ∧
      c.time ≤ 68*(Links.distance L.n x y).log2+136 ∧ (∀ s ∈ c.states, s.heap = mem) := by
  let a := t.climb key (L.rootHeight+1) f
  obtain ⟨mid,up,am,pm⟩ := climb_walk heap target (L.rootHeight+1) f x 0 reg args fingers aligned (by omega)
  obtain ⟨covered,_,_⟩ := t.climb_spec target (L.rootHeight+1) f x 0 aligned (by omega) (by omega)
  let b := t.descend key (L.rootHeight+1) a.1
  obtain ⟨fin,down,pf⟩ := descend_walk heap target (L.rootHeight+1) a.1 mid am pm covered
    (by have := L.hbound a.1; omega)
  obtain ⟨call,ht,hs⟩ := (up.then_ down).call (haltEntry blocks 0 5 rfl)
  obtain ⟨hl,hh,hb⟩ := t.search_bound target aligned
  change a.2+b.2 ≤ 2*(Links.distance L.n x y).log2+4 at hb
  change call.time ≤ 34*a.2+16*b.2 at ht
  exact ⟨b.1,fin,call,hl,hh,pf,by omega,hs⟩

end DCH.FingerTree.SearchMachine
