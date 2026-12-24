module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ScanLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open SymbolicApply PerturbCmp
namespace Scan

variable {f h : Heap} {back : Bool} {d : Line} {start stop : Word}
    {vs : List TaggedPoint} {x : Loc}

/-- The last test was made on an actual vertex of the slice. A positive
result is possible only at the exclusive end of the slice. -/
theorem last_read {lane : List Loc} (onLane : On lane start)
    (move : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → On lane (r (link back)))
    (path : Path f back stop start vs)
    (inc : Seed.Contains f h) (ne : vs ≠ []) (d : Line) (prev flag : Word) :
    ∃ i r j v, lastAt h back (rayLine d) vs start prev = .ptr i ∧
      On lane (.ptr i) ∧ f.lookup i = some r ∧ RayBit.Payload f back r j ∧ TaggedPointRow f j v ∧ v ∈ vs ∧
      exit (rayLine d) vs flag = Splitter.bitWord (strictlyAbove v (rayLine d)) ∧
      (strictlyAbove v (rayLine d) = true → r (link back) = stop) ∧
      ∃ pre post, vs = pre ++ v::post ∧
        (∀ w ∈ pre, strictlyAbove w (rayLine d) = true) ∧
        (strictlyAbove v (rayLine d) = true → post = []) := by
  induction path generalizing prev flag with
  | done => contradiction
  | @step i j r v vs more lk pay pt tail ih =>
    rw [lastAt,exit]
    by_cases pos : strictlyAbove v (rayLine d) = true
    · rw [ite_eq_left pos,ite_eq_left pos]
      by_cases empty : vs = []
      · subst vs
        have endp : ∀ {w}, Path f back stop w [] → w = stop := by intro w p;cases p;rfl
        exact ⟨i,r,j,v,rfl,onLane,lk,pay,pt,List.mem_cons_self,by rw [pos];rfl,fun _ => endp tail,[],[],rfl,by simp⟩
      rw [field,inc _ _ lk]
      have next_ : On lane (r (link back)) := by
        rcases onLane with bad|⟨x,m,e⟩
        · contradiction
        exact move x m r (Word.ptr.inj e ▸ lk)
      obtain ⟨a,b,c,y,k,on_,rd,p,t,m,e,l,pre,post,eq,all,done_⟩ := ih next_ empty (.ptr i) (.scalar 1)
      exact ⟨a,b,c,y,k,on_,rd,p,t,.tail _ m,e,l,v::pre,post,by rw [eq];rfl,
        by simpa using And.intro pos all,done_⟩
    rw [ite_eq_right pos,ite_eq_right pos]
    exact ⟨i,r,j,v,rfl,onLane,lk,pay,pt,List.mem_cons_self,
      by rw [Bool.eq_false_iff.mpr pos];rfl,fun e => (pos e).elim,[],vs,rfl,by simp [pos]⟩

theorem locate {τ : Params} {lane : List Loc} (path : Path f back stop start vs)
    (inc : Seed.Contains f h) (ne : vs ≠ []) (d : Line) (data : Lane τ f back vs lane)
    (onLane : On lane start)
    (wall : ∀ x ∈ lane, ∀ r, f.lookup x.addr = some r → r (link back) = stop → r 7 = .nil) :
    ∃ a b, Hit f back (lastAt h back (rayLine d) vs start .nil) (exit (rayLine d) vs .nil) a b ∧
      (∀ u ∈ b, Before τ a u) ∧
      ((b = none ∧ a ∈ lane ∧ side d a = true ∧ vs.getLast? = some a.point) ∨
       ∃ v x, b = some v ∧ (x ∈ lane ∨ TaggedPointRow f x.cache x.point) ∧ Incident f back x a v ∧ side d x = false ∧
         ∃ pre post, vs = pre ++ x.point::post ∧ ∀ w ∈ pre, strictlyAbove w (rayLine d) = true) := by
  obtain ⟨i,r,j,v,k,on_,rd,p,t,m,e,end_,pre,post,eq,all,done_⟩ :=
    last_read onLane data.move path inc ne d .nil .nil
  rcases on_ with bad|⟨x,hx,hx'⟩
  · contradiction
  obtain rfl := Word.ptr.inj hx'
  rw [k,e]
  cases p with
  | masked tag _ => exact (data.exposed _ hx _ rd tag).elim
  | vertex plain cache =>
    obtain rfl := Word.ptr.inj (cache.symm.trans (data.cache x hx _ rd))
    obtain rfl := (cache_eq (x:=x) ⟨_,data.point x hx,rfl,rfl,rfl⟩ t).symm
    cases bit : strictlyAbove x.point (rayLine d)
    · obtain ⟨y,hy,n,ord,d',lk⟩ := data.approach x hx _ rd plain m
      have pay := data.cache y hy _ lk
      cases back
      · exact ⟨y,some x,.edge rd cache plain n lk pay rfl,by simpa using ord,
          .inr ⟨x,x,rfl,.inl hx,.plain rd plain n lk pay rfl,bit,pre,post,eq,all⟩⟩
      exact ⟨x,some y,.edge rd cache plain n lk pay rfl,by simpa using ord,
        .inr ⟨y,x,rfl,.inl hx,.plain rd plain n lk pay rfl,bit,pre,post,eq,all⟩⟩
    exact ⟨x,none,.wall rd cache,by simp,.inl ⟨rfl,hx,bit,by rw [eq,done_ bit];simp⟩⟩
  | @shortcut n row own cut pay =>
    obtain ⟨c,before,w,rfl,lk,l,r',ord⟩ := data.cuts x hx _ rd n own
    obtain rfl := Option.some.inj (cut.symm.trans lk)
    let y := if back then c.left else c.right
    have hy : TaggedPointRow f y.cache y.point := by unfold y;split <;> assumption
    have key : cutRow c before w (RayBit.far back) = .ptr y.cache := by cases back <;> rfl
    obtain rfl := Word.ptr.inj (pay.symm.trans key)
    obtain rfl := (cache_eq (x:=y) hy t).symm
    have bit : strictlyAbove y.point (rayLine d) = false := by
      apply Bool.eq_false_iff.mpr
      intro pos
      have bad := (wall x hx _ rd (end_ pos)).symm.trans own
      contradiction
    rw [bit]
    exact ⟨c.left,some c.right,.cut rd own lk,by simpa using ord,
      .inr ⟨c.right,y,rfl,.inr hy,.shortcut lk rfl,bit,pre,post,eq,all⟩⟩

end Scan
end DCH.Unified.Merger.DisjointCoreTwoPhase
