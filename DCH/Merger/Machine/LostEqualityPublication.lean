module

public import DCH.Merger.Machine.LostEqualityEmit
public import DCH.Merger.Machine.LostEqualityRelink

/-! Publish an emitted site interval and update its entire directory
from the previous one. Only one surviving link is changed, then a
bounded walk installs the new incoming-cell pointers in the owners. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Historical
open scoped Classical

theorem Keys.copy_eight {h k : Storage} {xs ys} (old : Keys h xs ys) (keep : ∀i,read k i 8=read h i 8) : Keys k xs ys := by
  induction old with | nil => exact .nil | cons first _ ih => exact .cons ((keep _).trans first) ih

theorem StampRows.copy_links {h k : Storage} {stop : Word} {xs} (old : StampRows h stop xs) (keys : k.keys=h.keys)
    (keep : ∀v∈xs,∀f,f=1 ∨ f=3 → read k v.1 f=read h v.1 f) : StampRows k stop xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih => exact ⟨(keep _ List.mem_cons_self _ (.inr rfl)).trans old.1,(keep _ List.mem_cons_self _ (.inl rfl)).trans old.2.1,
      keys ▸ old.2.2.1,old.2.2.2.1,ih old.2.2.2.2 (fun q m => keep q (.tail _ m))⟩

def stampPorts : Code := .seq (assign (.copy 62 64)) (assign (.copy 63 65))
def attachSites : Routine R F := .seq 5 ((putField 68 1 62 : Code).code 5) (.seq 5 (stampPorts.code 5) publishSites)

theorem attach_sites (s : Mem) {S V G} {table : CandidateTable S} {a b p q : SiteEnd S V G}
    {full : Sites table a b} (part : full.Local p q) (guard : SiteEnd S V G→ℕ) (first : ℕ) (pre was post : List SiteRow)
    (prior : Directory s.heap guard full first (pre++was++post))
    (preSize : pre.length=part.before.records.length) (oldSize : was.length=part.live.records.length)
    {S' T K} {tab : CandidateTable S'} {a' b' p' q' : SiteEnd S' T K} {next : Sites tab a' b'}
    (newPart : next.Local p' q') (loc : SiteEnd S' T K→ℕ) (now : List SiteRow) (rs : Stamps)
    (sameFront : (a::part.before.records).map guard=(a'::newPart.before.records).map loc)
    (sameBack : part.after.records.map guard=newPart.after.records.map loc)
    (owners : rs.map Prod.snd=newPart.live.records.map loc) (cells : rs.map Prod.fst=now.map SiteRow.addr)
    (nd : ((a'::next.records).map loc).Nodup) (rows : StampRows s.heap (rowHead post) rs)
    (changed : Segment s.heap (rowHead post) now) (space : (first::(pre++now++post).map SiteRow.addr).Nodup)
    (pred_ : s.reg 68=.ptr (predecessor first pre)) (new_ : s.reg 62=headTo (rowHead post) now) (end_ : s.reg 63=rowHead post)
    (zero : s.reg 54=.scalar 0) :
    ∃t,attachSites.Runs s t ((stampNext.cost+2)*newPart.live.records.length+10) s.size ∧
      Directory t.heap loc next first (pre++now++post) ∧ t.heap.keys=s.heap.keys ∧
      (∀a f,(a≠predecessor first pre ∨ f≠1) → (a∉rs.map Prod.snd ∨ f≠8) → read t.heap a f=read s.heap a f) ∧
      ∀j : Reg,j∉[64,65,66,67] → t.reg j=s.reg j := by
  obtain ⟨u,link,start,all_,regs,frame,keys⟩ := relink_run s first pre was now post prior.initial prior.links changed space pred_ new_
  let k := (u.put 64 (u.reg 62)).put 65 (u.reg 63)
  have ports : stampPorts.exec u=some k := rfl
  have foreign (v) (mv : v∈rs) : v.1≠predecessor first pre := by
    have mem := predecessor_mem first pre
    have cp := List.mem_map_of_mem (f:=Prod.fst) mv
    rw [cells] at cp
    have nd' : ((first::pre.map SiteRow.addr)++(now.map SiteRow.addr++post.map SiteRow.addr)).Nodup := by
      simpa only [List.map_append,List.cons_append,List.append_assoc] using space
    exact fun eq => (List.nodup_append.mp nd').2.2 _ mem _ (List.mem_append_left _ cp) eq.symm
  have rows' := rows.copy_links (k:=k.heap) keys (fun v mv f _ => frame _ f (.inl (foreign v mv)))
  have startK : k.reg 64=stampHead (rowHead post) rs := by
    have diff : stampHead (rowHead post) rs=headTo (rowHead post) now := by cases rs <;> cases now <;> simp_all [stampHead,headTo]
    exact diff ▸ (congrFun regs 62).trans new_
  obtain ⟨t,stamps,dir,written,held⟩ := republish_directory k part guard first pre was post (prior.names.copy_eight (fun j => frame j 8 (.inr (by decide))))
    preSize oldSize newPart loc now rs sameFront sameBack owners cells nd rows' start all_ startK
    ((congrFun regs 63).trans end_) ((congrFun regs 54).trans zero)
  have uz : u.size=s.size := congrArg Finset.card keys
  have run := Routine.seq_runs 5 link (Routine.seq_runs 5 (stampPorts.sound 5 ports).1 stamps)
  refine ⟨t,run.mono (by change 1+1+(3+1+(_+4))≤_;omega) (by change max s.size (max u.size u.size)≤_;rw [uz];simp),
    dir,written.1.trans keys,fun a f h1 h8 => (written.2.2 a f h8).trans (frame a f h1),?_⟩
  intro j ne
  have safe : j∉[64,66,67] := by simp_all
  rw [held j safe]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simp [k,Store.put,ne,regs]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
