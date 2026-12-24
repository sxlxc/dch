module

public import DCH.Parametric.TaggedPhase

/-! The symbolic epoch reads the addressed primary and applies its
actual chunk transactions on both insertion and deletion. The raw
comparison heaps appear only in the proof of reachability. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TaggedPhase
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {b : TicketBook}

def install (s : TaggedPhase hs hp b j) (p : Point) (big : 256≤j) (room : s.count+1≤2^(j+1))
    (fresh : p∉s.live) (permit : p∈b.domain) : TimeM ℕ (TaggedPhase hs hp b j) :=
  let z := s.frame.add p big room fresh
  let next := z.data.execute hp b.decode b.tag j s.idx
  let work := (s.frame.store.add hs (degree j) (rankBudget j) p).time+next.time
  let map := LineMap.write s.owners p z.data.primary.address
  let observed := s.frame.add_read p big room fresh
  ⟨⟨z.after,next.ret,map.ret,s.deletes,s.spent+work,(LineMap.write_size ..).trans ((Nat.succ_le_succ s.size).trans_eq z.count.symm),
    by rw [observed.2.1,observed.1,s.numbered,z.count],by
      intro i q read;change z.after.read i=some q at read
      rw [observed.2.2] at read
      rw [LineMap.read_write]
      split at read
      next e => obtain rfl := Option.some.inj read;rw [ite_eq_left rfl];exact congrArg some e.symm
      next _ =>
        have ne : q≠p := fun e => fresh ((s.frame.visible p).mpr ⟨i,e ▸ read⟩)
        rw [ite_eq_right ne];exact s.names _ _ read,by
      obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,sub⟩ := s.history
      cases n with | mk f t ok safe =>
        dsimp only at eq;subst f
        let a : Dynamic.Local hs hp b.decode b.tag j := ⟨s.frame,t,ok,safe⟩
        have step := SymbolicTrace.add tr p big room fresh (b.named permit).2
        refine ⟨(a.insert p big room fresh (b.named permit).2).ret,ps++[p],_,_,_,_,rfl,step,?_⟩
        intro x m;rcases List.mem_append.mp (List.mem_toFinset.mp m) with old|new_
        · exact sub (List.mem_toFinset.mpr old)
        · exact List.mem_singleton.mp new_ ▸ permit⟩,work+map.time+3⟩

theorem install_ok (s : TaggedPhase hs hp b j) (p : Point) (big room fresh permit) (mon : Monotone E) :
    let z := s.install p big room fresh permit
    z.ret.count=s.count+1 ∧ z.ret.live=Insert.insert p s.live ∧
      z.time+z.ret.balance≤s.balance+symbolicFee hs hp*j+2*logBudget s.count+5 := by
  let z := s.frame.add p big room fresh
  let goal := s.install p big room fresh permit
  let t := (s.frame.store.add hs (degree j) (rankBudget j) p).time+(z.data.execute hp b.decode b.tag j s.idx).time
  have before := s.funds big mon
  have after_ := goal.ret.funds big mon
  have map := (LineMap.write_ok s.owners p z.data.primary.address).2
  have size := Rebuild.logBudget_mono s.size
  have eq : goal.ret.count=s.count+1 := z.count
  change s.spent+s.balance=symbolicFee hs hp*((s.count+2^j)*j+s.deletes*(E (j^4))^2) at before
  change s.spent+t+goal.ret.balance=symbolicFee hs hp*((goal.ret.count+2^j)*j+s.deletes*(E (j^4))^2) at after_
  rw [eq] at after_
  refine ⟨eq,z.geometry,?_⟩
  change t+(LineMap.write s.owners p z.data.primary.address).time+3+goal.ret.balance≤_
  change logBudget s.owners.size≤logBudget s.count at size
  nlinarith only [before,after_,map,size]

def hit (s : TaggedPhase hs hp b j) (p : Point) : TimeM ℕ (Option (Address × Cell (epochHeight j))) :=
  let z := LineMap.lookup s.owners p
  ⟨z.ret.bind (fun i => (s.frame.epoch.head.directory.cells i).map (fun c => (i,c))),z.time+2⟩

def LiveHit (s : TaggedPhase hs hp b j) (p : Point) (r : Address × Cell (epochHeight j)) :=
  s.frame.epoch.head.directory.cells r.1=some r.2 ∧ r.2.live=true ∧ r.2.line=p

theorem actual_hit (s : TaggedPhase hs hp b j) (p : Point) (present : p∈s.live) :
    ∃ r,(s.hit p).ret=some r ∧ s.LiveHit p r := by
  obtain ⟨a,fields,idx⟩ := s.geom
  have h := a.actual_hit p (by simpa only [LocalPhase.live,fields] using present)
  simpa only [LocalPhase.hit,LocalPhase.LiveHit,fields,idx,hit,LiveHit] using h

def remove (s : TaggedPhase hs hp b j) (p : Point) (big : 256≤j) (member : p∈s.live) : TimeM ℕ (TaggedPhase hs hp b j) :=
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p member)
  let i := k.ret.1.1
  let c := k.ret.1.2
  let loc := k.ret.2.1
  let alive := k.ret.2.2.1
  let z := s.frame.erase i c loc alive big Rebuild.logBudget_mono
  let next := z.data.execute hp b.decode b.tag j s.idx
  let work := (s.frame.store.remove hs (rankBudget j) s.frame.epoch.valid.2.2 i).time+next.time
  let read := s.frame.erase_read i c loc alive big Rebuild.logBudget_mono
  ⟨⟨z.after,next.ret,s.owners,s.deletes+1,s.spent+work,s.size.trans_eq z.count.symm,read.1.trans (s.numbered.trans z.count.symm),by
    intro r q m;change z.after.read r=some q at m;rw [read.2] at m
    split at m
    · contradiction
    · exact s.names _ _ m,by
    obtain ⟨n,ps,sc,cs,tm,prim,eq,tr,sub⟩ := s.history
    cases n with | mk f t ok safe =>
      dsimp only at eq;subst f
      let a : Dynamic.Local hs hp b.decode b.tag j := ⟨s.frame,t,ok,safe⟩
      have step := SymbolicTrace.erase tr i c loc alive big Rebuild.logBudget_mono
      exact ⟨(a.erase i c loc alive big Rebuild.logBudget_mono).ret,ps,_,_,_,_,rfl,step,sub⟩⟩,k.time+work+3⟩

theorem remove_ok (s : TaggedPhase hs hp b j) (p : Point) (big member) (mon : Monotone E) :
    let z := s.remove p big member
    z.ret.count=s.count ∧ z.ret.live=s.live.erase p ∧
      z.time+z.ret.balance≤s.balance+symbolicFee hs hp*(E (j^4))^2+2*logBudget s.count+6 := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p member)
  let i := k.ret.1.1
  let c := k.ret.1.2
  let z := s.frame.erase i c k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  let goal := s.remove p big member
  let t := (s.frame.store.remove hs (rankBudget j) s.frame.epoch.valid.2.2 i).time+(z.data.execute hp b.decode b.tag j s.idx).time
  have before := s.funds big mon
  have after_ := goal.ret.funds big mon
  have map := (LineMap.lookup_ok s.owners p).2
  have size := Rebuild.logBudget_mono s.size
  have eq : goal.ret.count=s.count := z.count
  change s.spent+s.balance=symbolicFee hs hp*((s.count+2^j)*j+s.deletes*(E (j^4))^2) at before
  change s.spent+t+goal.ret.balance=symbolicFee hs hp*((goal.ret.count+2^j)*j+(s.deletes+1)*(E (j^4))^2) at after_
  rw [eq] at after_
  refine ⟨eq,z.geometry.trans (congrArg (Finset.erase s.live) k.ret.2.2.2),?_⟩
  change (LineMap.lookup s.owners p).time+2+t+3+goal.ret.balance≤_
  change logBudget s.owners.size≤logBudget s.count at size
  nlinarith only [before,after_,map,size]

end DCH.Parametric.Outer.Catalog.TaggedPhase
