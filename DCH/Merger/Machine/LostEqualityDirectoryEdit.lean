module

public import DCH.Merger.Machine.LostEqualityPositions

/-! Renew the guard-to-site directory for an edited interval. The publisher
reassigns each middle owner's incoming cell. Owners of both exterior
threads retain their original incoming pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Historical
open scoped Classical

theorem Keys.split {h : Storage} (us vs as_ bs : List ℕ) (k : Keys h (us++vs) (as_++bs)) (sz : us.length=as_.length) :
    Keys h us as_ ∧ Keys h vs bs := by
  induction us generalizing as_ with
  | nil => cases as_ <;> simp_all [Keys]
  | cons x xs ih =>
    cases as_ with
    | nil => simp at sz
    | cons a as_ =>
      obtain ⟨head,rest⟩ := List.forall₂_cons.mp k
      obtain ⟨one,two⟩ := ih as_ rest (Nat.succ.inj sz)
      exact ⟨.cons head one,two⟩

theorem Keys.held {h k : Storage} {xs ys rs} (prior : Keys h xs ys) (wr : Stamped h k rs)
    (apart : xs.Disjoint (rs.map Prod.snd)) : Keys k xs ys := by
  induction prior with
  | nil => exact .nil
  | cons first _ ih =>
    obtain ⟨off,later⟩ := List.disjoint_cons_left.mp apart
    exact .cons ((wr.2.2 _ _ (.inl off)).trans first) (ih later)

theorem Stamped.replace_keys {h k : Storage} {pre was post addrs removed kept : List ℕ} {rs : Stamps}
    (out : Stamped h k rs) (old : Keys h (pre++was++post) (addrs++removed++kept))
    (before : pre.length=addrs.length) (width : was.length=removed.length)
    (nd : (pre++rs.map Prod.snd++post).Nodup) :
    Keys k (pre++rs.map Prod.snd++post) (addrs++rs.map Prod.fst++kept) := by
  obtain ⟨left,right⟩ := old.split (pre++was) post (addrs++removed) kept (by simp only [List.length_append,before,width])
  obtain ⟨front,_⟩ := left.split pre was addrs removed before
  obtain ⟨l,_,sep⟩ := List.nodup_append.mp nd
  have ended : post.Disjoint (rs.map Prod.snd) := fun i m hit => sep i (List.mem_append_right _ hit) i m rfl
  exact List.rel_append (List.rel_append (front.held out (fun i m found => (List.nodup_append.mp l).2.2 i m i found rfl)) out.keys_on) (right.held out ended)

theorem write_directory (s : Mem) {S V G} {table : CandidateTable S} {a b : SiteEnd S V G}
    (ss : Sites table a b) (guard : SiteEnd S V G→ℕ) (first : ℕ) (xs : List SiteRow) (rs : Stamps)
    (owners : rs.map Prod.snd=(a::ss.records).map guard) (cells : rs.map Prod.fst=first::xs.map SiteRow.addr)
    (rows : StampRows s.heap .nil rs) (nd : ((a::ss.records).map guard).Nodup)
    (initial : read s.heap first 1=some (rowHead xs)) (sites : Stream s.heap xs)
    (start : s.reg 64=.ptr first) (stop : s.reg 65=.nil) (zero : s.reg 54=.scalar 0) :
    ∃t,publishSites.Runs s t ((stampNext.cost+2)*(ss.records.length+1)+4) s.size ∧
      Directory t.heap guard ss first xs ∧ Stamped s.heap t.heap rs := by
  have at_ : s.reg 64=stampHead .nil rs := by cases rs <;> simp_all [stampHead]
  have length_ := congrArg List.length owners
  simp only [List.length_map,List.length_cons] at length_
  obtain ⟨t,run,wr,regs⟩ := publish_sites s .nil rs rows (owners ▸ nd) at_ stop zero
  exact ⟨t,length_ ▸ run,Directory.published wr owners cells initial sites,wr⟩

theorem republish_directory (s : Mem) {S V G} {table : CandidateTable S} {a b p q : SiteEnd S V G}
    {full : Sites table a b} (part : full.Local p q) (guard : SiteEnd S V G→ℕ) (first : ℕ)
    (pre was post : List SiteRow) (prior : Keys s.heap ((a::full.records).map guard) (first::(pre++was++post).map SiteRow.addr))
    (preSize : pre.length=part.before.records.length) (oldSize : was.length=part.live.records.length)
    {S' T K} {tab : CandidateTable S'} {a' b' p' q' : SiteEnd S' T K} {next : Sites tab a' b'}
    (newPart : next.Local p' q') (name_ : SiteEnd S' T K→ℕ) (now : List SiteRow) (rs : Stamps)
    (sameFront : (a::part.before.records).map guard=(a'::newPart.before.records).map name_)
    (sameBack : part.after.records.map guard=newPart.after.records.map name_)
    (owners : rs.map Prod.snd=newPart.live.records.map name_) (cells : rs.map Prod.fst=now.map SiteRow.addr)
    (nd : ((a'::next.records).map name_).Nodup) (rows : StampRows s.heap (rowHead post) rs)
    (initial : read s.heap first 1=some (rowHead (pre++now++post))) (links : Stream s.heap (pre++now++post))
    (start : s.reg 64=stampHead (rowHead post) rs) (stop : s.reg 65=rowHead post) (zero : s.reg 54=.scalar 0) :
    ∃t,publishSites.Runs s t ((stampNext.cost+2)*newPart.live.records.length+4) s.size ∧
      Directory t.heap name_ next first (pre++now++post) ∧ Stamped s.heap t.heap rs ∧
      ∀j : Reg,j∉[64,66,67] → t.reg j=s.reg j := by
  have recs := congrArg Sites.records part.same
  have oldKeys : Keys s.heap (((a::part.before.records).map guard++part.live.records.map guard)++part.after.records.map guard)
      (((first::pre.map SiteRow.addr)++was.map SiteRow.addr)++post.map SiteRow.addr) := by
    simpa only [Sites.append_records,List.map_cons,List.map_append,List.append_assoc,List.cons_append]
      using (recs ▸ prior : Keys s.heap ((a::(part.before.append (part.live.append part.after)).records).map guard) (first::(pre++was++post).map SiteRow.addr))
  have shape : (a'::next.records).map name_=(a'::newPart.before.records).map name_++newPart.live.records.map name_++newPart.after.records.map name_ := by
    rw [show next.records=newPart.before.records++(newPart.live.records++newPart.after.records) by simpa only [Sites.append_records] using congrArg Sites.records newPart.same]
    simp [List.map_append,List.append_assoc]
  have order : ((a::part.before.records).map guard++rs.map Prod.snd++part.after.records.map guard).Nodup := by
    simpa only [sameFront,sameBack,owners,←shape] using nd
  have nd' := (List.nodup_append.mp (List.nodup_append.mp order).1).2.1
  obtain ⟨t,run,wr,regs⟩ := publish_sites s (rowHead post) rs rows nd' start stop zero
  have freshKeys := wr.replace_keys oldKeys (by simp [preSize]) (by simp [oldSize]) order
  have all : Keys t.heap ((a'::next.records).map name_) (first::(pre++now++post).map SiteRow.addr) := by
    rw [shape,←sameFront,←sameBack,←owners]
    simpa only [List.map_append,List.cons_append,cells] using freshKeys
  have size := congrArg List.length owners
  simp only [List.length_map] at size
  exact ⟨t,size ▸ run,⟨all,(wr.2.2 _ 1 (.inr (by decide))).trans initial,stream_after_stamps wr links⟩,wr,regs⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
