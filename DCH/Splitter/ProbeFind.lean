module

public import DCH.Splitter.ProbeRun
import Mathlib.Tactic

/-! A successful test names an absolute key. Recover its concrete leaf with two simultaneous finger ascents and one descent. All decisions use the cached keys and links. The distance to the nearer interval end appears only in the bound. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L}

structure Ends (w : Span L) where
  first : ι
  last : ι
  hfirst : L.height first=0
  hlast : L.height last=0
  low : L.start first=w.base
  high : L.stop last=w.past

def near (t : Links ι ℕ) (key : ℕ) (a b : ι) : Option ι :=
  (t.nearby a key).orElse (fun _ => t.nearby b key)

def climb (t : Links ι ℕ) (key : ℕ) : ℕ → ι → ι → ι × ℕ
  | 0,a,_ => (a,0)
  | fuel+1,a,b =>
    match near t key a b with
    | some v => (v,1)
    | none =>
      let q := climb t key fuel (t.parent a) (t.parent b)
      (q.1,q.2+1)

variable {i key d : ℕ} {a b : ι}

theorem climb_spec (hit : L.Key key (i-1)) (lower : w.base< i) (upper : i≤w.past)
    (atLeft : L.Covers a w.base) (atRight : L.Covers b (w.past-1))
    (ha : L.height a=d) (hb : L.height b=d)
    (fuel : ℕ) (enough : L.rootHeight<fuel+d) (start : d≤allowance w i) :
    let r := climb t key fuel a b
    L.Covers r.1 (i-1) ∧ L.height r.1+1=r.2+d ∧ L.height r.1≤allowance w i := by
  induction fuel generalizing d a b with
  | zero =>
    have hh := L.hbound a
    rw [ha] at hh
    omega
  | succ fuel ih =>
    rw [climb]
    cases seen : near t key a b with
    | some v =>
      have ok : L.height v=d ∧ L.Covers v (i-1) := by
        cases first : t.nearby a key with
        | some u =>
          simp [near,first] at seen
          subst u
          obtain ⟨height,covered⟩ := t.nearby_hit hit first
          exact ⟨height.trans ha,covered⟩
        | none =>
          simp [near,first] at seen
          obtain ⟨height,covered⟩ := t.nearby_hit hit seen
          exact ⟨height.trans hb,covered⟩
      dsimp only
      exact ⟨ok.2,by rw [ok.1,Nat.add_comm],ok.1 ▸ start⟩
    | none =>
      have both : t.nearby a key=none ∧ t.nearby b key=none := by
        cases h : t.nearby a key with
        | some v => simp [near,h] at seen
        | none => exact ⟨rfl,by simpa [near,h] using seen⟩
      have ha' := t.nearby_miss hit atLeft both.1
      have hb' := t.nearby_miss hit atRight both.2
      rw [ha,Nat.dist_eq_sub_of_le (by omega)] at ha'
      rw [hb,Nat.dist_eq_sub_of_le_right (by omega)] at hb'
      have advance : d+1≤allowance w i := by
        let dist := min (i-w.base) (w.size+1-(i-w.base))
        have pos : 0<2^d := by positivity
        have progress : 2^d≤dist := by unfold dist Span.size;omega
        exact Nat.succ_le_succ ((Nat.le_log2 (by omega : dist≠0)).mpr progress)
      have deep : d<L.rootHeight := by
        by_contra! ge
        have hh := L.hbound a
        obtain ⟨s,e⟩ := L.rootCovers a (by omega)
        have before : ¬key<t.low a := by rw [hit.before,s];omega
        have after : ¬t.high a<key := by rw [hit.after,e];have := hit.real;omega
        have miss := both.1
        simp [Links.nearby,before,after] at miss
      have move {p : ι} {x} (h : L.Covers p x) : L.Covers (t.parent p) x :=
        ⟨(L.contains _).1.trans h.1,h.2.trans_le (L.contains _).2⟩
      obtain ⟨found,eq,paid⟩ := ih (move atLeft) (move atRight)
        ((L.ascends a (ha ▸ deep)).trans (congrArg (·+1) ha))
        ((L.ascends b (hb ▸ deep)).trans (congrArg (·+1) hb)) (by omega) advance
      dsimp only
      exact ⟨found,by omega,paid⟩

def find (t : Links ι ℕ) (key height : ℕ) (a b : ι) : ι × ℕ :=
  let top := climb t key (height+1) a b
  let leaf := t.descend key (height+1) top.1
  (leaf.1,top.2+leaf.2)

theorem find_spec (e : Ends w) (hit : L.Key key (i-1)) (lower : w.base< i) (upper : i≤w.past) :
    let q := find t key L.rootHeight e.first e.last
    L.start q.1=i-1 ∧ L.height q.1=0 ∧ q.2≤2*allowance w i+2 := by
  have first : L.Covers e.first w.base :=
    ⟨e.low.le,e.low ▸ L.nonempty e.first⟩
  have last : L.Covers e.last (w.past-1) := by
    have := L.nonempty e.last
    have := e.high
    unfold Layout.Covers
    omega
  let q := climb t key (L.rootHeight+1) e.first e.last
  obtain ⟨found,eq,paid⟩ := climb_spec hit lower upper first last e.hfirst e.hlast
    (L.rootHeight+1) (by omega) (Nat.zero_le _)
  obtain ⟨start,height,visits⟩ := t.descend_spec hit (L.rootHeight+1) q.1
    (Nat.lt_succ_of_le (L.hbound _)) found
  change L.height q.1+1=q.2+0 at eq
  change L.height q.1≤allowance w i at paid
  exact ⟨start,height,by change q.2+(t.descend key (L.rootHeight+1) q.1).2≤_;omega⟩

end Interval
end DCH.OracleArray.ProbeTree
