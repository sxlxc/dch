module

public import DCH.Parametric.LocalDelete

/-! Rebuild at a fresh degree by enumerating live owned cells and
reinserting exactly their contents, keeping historical and local
insertion counts distinct. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.LocalPhase
open Kinetic IntervalTree Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ} {U : Set Point}

/-- A bounded loop of checked insertions, whose running credit is
telescoped in the course of folding the input list. -/
structure Loading (S : Type) (usable : Point→Prop) (limit fee : ℕ) (priced : Prop) where
  size : S→ℕ
  lines : S→Finset Point
  credit : S→ℕ
  step : (s : S) → (p : Point) → p∉lines s → usable p → size s+1≤limit → TimeM ℕ S
  correct : ∀ s p fresh inc room,
    let out := step s p fresh inc room
    size out.ret=size s+1 ∧ lines out.ret=Insert.insert p (lines s) ∧ (priced → out.time+credit out.ret≤credit s+fee)

def Loading.Fold {S usable lim fee priced} (alg : Loading S usable lim fee priced) (xs : List Point) :=
  (s : S) → xs.Nodup → (∀ x∈xs,x∉alg.lines s) → (∀ x∈xs,usable x) → alg.size s+xs.length≤lim →
  {z : TimeM ℕ S // alg.size z.ret=alg.size s+xs.length ∧ alg.lines z.ret=xs.toFinset∪alg.lines s ∧
    (priced → z.time+alg.credit z.ret≤alg.credit s+xs.length*(fee+1)+1)}

def Loading.advance {S usable lim fee priced} (alg : Loading S usable lim fee priced) (p : Point) (ps : List Point)
    (recurse : alg.Fold ps) : alg.Fold (p::ps) := fun s nd abs allow fit =>
    let cap : alg.size s+1≤lim := by simp only [List.length_cons] at fit;omega
    let first := alg.step s p (abs p List.mem_cons_self) (allow p List.mem_cons_self) cap
    let ok := alg.correct s p (abs p List.mem_cons_self) (allow p List.mem_cons_self) cap
    let tail := recurse first.ret (List.nodup_cons.mp nd).2
      (by
        intro x m; rw [show alg.lines first.ret=Insert.insert p (alg.lines s) from ok.2.1,Finset.mem_insert]
        exact fun h => h.elim (fun e => (List.nodup_cons.mp nd).1 (e ▸ m)) (abs x (List.mem_cons_of_mem _ m)))
      (fun x m => allow x (List.mem_cons_of_mem _ m))
      (by rw [show alg.size first.ret=alg.size s+1 from ok.1];simp only [List.length_cons] at fit;omega)
    ⟨⟨tail.1.ret,first.time+tail.1.time+1⟩,by
      obtain ⟨cnt,live,work⟩ := tail.2
      change alg.size first.ret=alg.size s+1 ∧ alg.lines first.ret=Insert.insert p (alg.lines s) ∧ (priced → first.time+alg.credit first.ret≤_) at ok
      refine ⟨cnt.trans ?_,live.trans ?_,?_⟩
      · rw [ok.1,List.length_cons];omega
      · rw [ok.2.1,List.toFinset_cons,Finset.union_insert,Finset.insert_union]
      · intro pricing
        have left := ok.2.2 pricing;have right := work pricing
        change first.time+tail.1.time+1+alg.credit tail.1.ret≤_
        rw [List.length_cons,Nat.add_mul,Nat.one_mul];omega⟩

def Loading.run {S usable lim fee priced} (alg : Loading S usable lim fee priced) (xs : List Point) : alg.Fold xs :=
  List.rec (motive:=alg.Fold) (fun s _ _ _ _ => ⟨⟨s,1⟩,by simp;omega⟩) (alg.advance) xs


def loader (big : 256≤j) (limit : ℕ) (room : limit≤2^(j+1)) :
    Loading (LocalPhase hs hp point tag U j) (fun x => x∈U ∧ point (tag x)=x) limit
      (Dynamic.fixedFactor hs hp*j+2*logBudget limit+4) (PairSeparated U ∧ Monotone E) where
  size := count
  lines := live
  credit := balance
  step s p fresh inc cap := s.install p big (cap.trans room) fresh inc.2 inc.1
  correct s p fresh inc cap := by
    let result := s.install p big (cap.trans room) fresh inc.2 inc.1
    let z := s.data.outer.add p big (cap.trans room) fresh
    refine ⟨z.count,z.geometry,?_⟩
    rintro ⟨gen,mon⟩
    have paid := (s.install_ok gen mon p big (cap.trans room) fresh inc.2 inc.1).2.2
    have lg := Nat.mul_le_mul_left 2 (Rebuild.logBudget_mono (show s.count≤limit by omega))
    exact paid.trans (by omega)

abbrev reload (big : 256≤j) (limit : ℕ) (room : limit≤2^(j+1)) :=
  (loader (hs:=hs) (hp:=hp) (point:=point) (tag:=tag) (U:=U) big limit room).run

def resetAny (s : LocalPhase hs hp point tag U j)
    (k : ℕ) (large : 256≤k) (limit : ℕ) (prior : s.count≤limit) (room : limit≤2^(k+1)) :
    TimeM ℕ (LocalPhase hs hp point tag U k) :=
  let xs := s.survivors
  let all := s.surviving
  let seed := empty hs hp point tag U k
  let next := reload large limit room xs.ret seed all.1 (by intro p _ m;exact Finset.notMem_empty _ m)
    (fun p m => let kept := all.2.1 ▸ List.mem_toFinset.mpr m;⟨s.inside kept,s.data.tickets _ kept⟩)
    (show 0+xs.ret.length≤limit by rw [Nat.zero_add];exact all.2.2.trans prior)
  ⟨next.1.ret,xs.time+next.1.time+s.data.words+4*s.index.size+setupCost k+3⟩

abbrev reset (s : LocalPhase hs hp point tag U j) (_gen : PairSeparated U) (_mon : Monotone E)
    (k : ℕ) (large : 256≤k) (limit : ℕ) (prior : s.count≤limit) (room : limit≤2^(k+1)) :=
  s.resetAny k large limit prior room

theorem resetAny_shape (s : LocalPhase hs hp point tag U j)
    (k : ℕ) (large : 256≤k) (limit : ℕ) (prior : s.count≤limit) (room : limit≤2^(k+1)) :
    let z := s.resetAny k large limit prior room
    z.ret.count=s.live.card ∧ z.ret.live=s.live := by
  let all := s.surviving
  let seed := empty hs hp point tag U k
  let step := reload large limit room s.survivors.ret seed all.1 (by intro p _ m;exact Finset.notMem_empty _ m)
    (fun p m => let kept := all.2.1 ▸ List.mem_toFinset.mpr m;⟨s.inside kept,s.data.tickets _ kept⟩)
    (show 0+s.survivors.ret.length≤limit by rw [Nat.zero_add];exact all.2.2.trans prior)
  have len := (List.toFinset_card_of_nodup all.1).symm.trans (congrArg Finset.card all.2.1)
  obtain ⟨n,l,_⟩ := step.2
  change step.1.ret.live=s.survivors.ret.toFinset∪seed.live at l
  exact ⟨n.trans ((Nat.zero_add _).trans len),l.trans (by rw [show seed.live=∅ from rfl,Finset.union_empty,all.2.1])⟩

theorem reset_ok (s : LocalPhase hs hp point tag U j) (gen : PairSeparated U) (mon : Monotone E)
    (k : ℕ) (old : 256≤j) (large : 256≤k) (limit : ℕ) (prior : s.count≤limit) (room : limit≤2^(k+1)) :
    let z := s.reset gen mon k large limit prior room
    z.ret.count=s.live.card ∧ z.ret.live=s.live ∧ z.time+z.ret.balance≤
      Dynamic.fixedFactor hs hp*(2^k*k)+s.count*(Dynamic.fixedFactor hs hp*k+2*logBudget limit+15)+
      20000*(hp.factor+(Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)*(s.count+2^j+1)+2000*2^k+10 := by
  obtain ⟨d,issues,reach⟩ := s.reached
  have space := reach.space old
  have init := (Dynamic.reserve_start (hs:=hs) (hp:=hp) (point:=point) (tag:=tag) U k 0).2
  have raw := (scan_ok s.data.outer.read s.count).2
  change s.survivors.time≤4*s.count+1 at raw
  have cap := (epoch_storage large).2
  have size : setupCost k≤1920*2^k+1 := by unfold setupCost;omega
  have len := (List.toFinset_card_of_nodup s.surviving.1).symm.trans (congrArg Finset.card s.surviving.2.1)
  let seed := empty hs hp point tag U k
  let all := s.surviving
  let next := reload large limit room s.survivors.ret seed all.1 (by intro p _ m;exact Finset.notMem_empty _ m)
    (fun p m => let kept := all.2.1 ▸ List.mem_toFinset.mpr m;⟨s.inside kept,s.data.tickets _ kept⟩)
    (show 0+s.survivors.ret.length≤limit by rw [Nat.zero_add];exact all.2.2.trans prior)
  obtain ⟨count,visible,priced⟩ := next.2
  have paid := priced ⟨gen,mon⟩
  change next.1.ret.live=s.survivors.ret.toFinset∪seed.live at visible
  change next.1.time+next.1.ret.balance≤seed.balance+s.survivors.ret.length*(Dynamic.fixedFactor hs hp*k+2*logBudget limit+5)+1 at paid
  have clean : next.1.ret.live=s.live := by rw [visible,show seed.live=∅ from rfl,Finset.union_empty,s.surviving.2.1]
  have total := Nat.mul_le_mul_right (Dynamic.fixedFactor hs hp*k+2*logBudget limit+5) s.surviving.2.2
  have funds : seed.balance≤Dynamic.fixedFactor hs hp*2^k*k := init
  change s.data.words≤20000*(hp.factor+(Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)*(s.count+2^j+1) at space
  refine ⟨count.trans ((Nat.zero_add _).trans len),clean,?_⟩
  change s.survivors.time+next.1.time+s.data.words+4*s.index.size+setupCost k+3+next.1.ret.balance≤_
  have sparse : s.index.size≤s.count := s.size
  nlinarith only [paid,funds,raw,space,size,total,sparse,Nat.zero_le s.count,Nat.zero_le (2^k)]

end DCH.Parametric.Outer.Catalog.LocalPhase
