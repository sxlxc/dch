module

public import DCH.Merger.Machine.LostEqualityPublication
public import DCH.Merger.Machine.LostEqualityWork

/-! A single native call refreshes the inward slots, attaches the new
site interval and republishes its owner directory. Both surviving wings
are shared, and all lookups use this one final heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Historical LostEquality
open scoped Classical

def maintain (side : Bool) : Routine R F := .seq 5 (refresh side) attachSites

variable {S V T U : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable U}
  {row : EdgeEquality S V G→EndRow} {next : EdgeEquality U T K→EndRow}
  {a b p q : SiteEnd S V G} {a' b' p' q' : SiteEnd U T K} {ss : Sites table a b} {ss' : Sites tab a' b'}
  {part : ss.Local p q} {part' : ss'.Local p' q'} {s : Mem} {P : Set ℕ} {loc loc' room : Point→ℕ} {D : Set Point} {side : Bool}

theorem predecessor_link {h : Storage} (i : ℕ) (pre xs : List SiteRow)
    (at_ : read h i 1=some (rowHead (pre++xs))) (stream : Stream h (pre++xs)) :
    read h (predecessor i pre) 1=some (rowHead xs) := by
  induction pre generalizing i with
  | nil => exact at_
  | cons z zs ih => exact ih z.addr stream.1.1 stream.2

theorem maintain_run (old : Window row part s.heap P loc room) (new_ : Window next part' s.heap P loc' room)
    (same : old.before=new_.before ∧ old.after_=new_.after_)
    (cols : ∀e,(row e).column=e.point.1) (faces : ∀e,Facing e (row e).pair)
    (cols' : ∀e,(next e).column=e.point.1) (faces' : ∀e,Facing e (next e).pair)
    (live : ∀p∈D,room p∈s.heap.keys) (unique : ∀x∈V∪T,∀y∈D,room x=room y → x=y)
    (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P) (newPub : ∀q,loc' q∉P)
    (cache : Cache s.heap D room side (logOf row ss))
    (guard : SiteEnd S V G→ℕ) (guard' : SiteEnd U T K→ℕ) (first : ℕ)
    (index : Directory s.heap guard ss first (old.before++old.middle++old.after_))
    (allPrivate : ∀v∈old.before++old.middle++old.after_,v.Private P)
    (sameFront : (a::part.before.records).map guard=(a'::part'.before.records).map guard')
    (sameBack : part.after.records.map guard=part'.after.records.map guard') (rs : Stamps)
    (owners : rs.map Prod.snd=part'.live.records.map guard') (cells : rs.map Prod.fst=new_.middle.map SiteRow.addr)
    (nd : ((a'::ss'.records).map guard').Nodup) (rows : StampRows s.heap (rowHead new_.after_) rs)
    (space : (first::(new_.before++new_.middle++new_.after_).map SiteRow.addr).Nodup)
    (cur : s.reg 52=headTo (rowHead old.after_) old.middle) (end_ : s.reg 55=rowHead old.after_)
    (cur' : s.reg 62=headTo (rowHead new_.after_) new_.middle) (end' : s.reg 63=rowHead new_.after_)
    (pred_ : s.reg 68=.ptr (predecessor first old.before)) (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) :
    ∃t,(maintain side).Runs s t (63*part.live.records.length+73*part'.live.records.length+24) s.size ∧
      Cache t.heap D room side (logOf next ss') ∧ Directory t.heap guard' ss' first (new_.before++new_.middle++new_.after_) ∧
      (∀i d,read t.heap i (field (!side) d)=read s.heap i (field (!side) d)) ∧ t.heap.keys=s.heap.keys ∧
      (∀i f,(i∉P ∨ f.val<4 ∨ 7<f.val) → (i≠predecessor first old.before ∨ f≠1) →
        (i∉rs.map Prod.snd ∨ f≠8) → read t.heap i f=read s.heap i f) ∧
      (∀q,Routing s.heap loc' room q → Routing t.heap loc' room q) ∧
      ∀j : Reg,preserved j → j≠55 → j∉[64,65,66,67] → t.reg j=s.reg j := by
  obtain ⟨u,sweep,refreshed,fr,other,hold⟩ := refresh_run old new_ same cols faces cols' faces' live unique private_ public_ newPub cache cur end_ cur' end' nil_ zero
  have dir : Directory u.heap guard ss first (old.before++old.middle++old.after_) :=
    ⟨index.names.copy_eight (fun i => fr.keep i 8 (.inr (.inr (by decide)))),(fr.keep _ 1 (.inr (.inl (by decide)))).trans index.initial,
      fr.stream allPrivate index.links⟩
  have raw := rows.copy_links (k:=u.heap) fr.keys (fun _ _ f hf => fr.keep _ f (.inr (.inl (by rcases hf with rfl|rfl <;> decide))))
  have newSeg := new_.links.framed fr (fun z m => (new_.private_ z m).1)
  obtain ⟨t,pub,result,keys,kept,regs⟩ := attach_sites u part guard first old.before old.middle old.after_ dir old.first.length_eq old.changed.length_eq
    part' guard' new_.middle rs sameFront sameBack owners cells nd (same.2 ▸ raw) (same.2 ▸ newSeg) (same.1 ▸ same.2 ▸ space)
    ((hold 68 (by unfold preserved safe;decide) (by decide)).trans pred_) (same.2 ▸ (hold 62 (by unfold preserved safe;decide) (by decide)).trans cur')
    (same.2 ▸ (hold 63 (by unfold preserved safe;decide) (by decide)).trans end') ((hold 54 (by unfold preserved safe;decide) (by decide)).trans zero)
  have fields (i : ℕ) (d g : Bool) : read t.heap i (field d g)=read u.heap i (field d g) :=
    kept i _ (.inr (by cases d <;> cases g <;> decide)) (.inr (by cases d <;> cases g <;> decide))
  have size : u.size=s.size := congrArg Finset.card fr.keys
  have full (i f) (clear_ : i∉P ∨ f.val<4 ∨ 7<f.val) (link : i≠predecessor first old.before ∨ f≠1)
      (stamp : i∉rs.map Prod.snd ∨ f≠8) : read t.heap i f=read s.heap i f := (kept i f link stamp).trans (fr.keep i f clear_)
  have link := predecessor_link first old.before (old.middle++old.after_)
    (by simpa only [List.append_assoc] using index.initial)
    (by simpa only [List.append_assoc] using index.links)
  refine ⟨t,(Routine.seq_runs 5 sweep pub).mono (by change 63*(_+_)+13+1+(10*_+10)≤_;omega) (by rw [size,max_self]),?_,
    same.1 ▸ same.2 ▸ result,fun i g => (fields i _ g).trans (other i g),keys.trans fr.keys,full,?_,fun j r h g => (regs j g).trans (hold j r h)⟩
  · intro q m g
    exact ⟨fun i hit => (fields _ side g).trans ((refreshed q m g).1 i hit),fun no => (fields _ side g).trans ((refreshed q m g).2 no)⟩

  · intro q route
    have nonbase : q.base≠predecessor first old.before := by
      obtain ⟨row,lk,_,y⟩ := route.payload.2
      have scalar : read s.heap q.base 1=some (.scalar q.point.2) := by simp [FingerTree.Code.read,lk,y]
      intro eq
      have w := Option.some.inj ((eq ▸ scalar).symm.trans link)
      rcases h : (old.middle++old.after_).head? with _|v <;> simp [rowHead,h,name] at w
    refine ⟨⟨(full _ 0 (.inr (.inl (by decide))) (.inr (by decide)) (.inr (by decide))).trans route.payload.1,
      base_copy route.payload.2 ?_⟩,(full _ 2 (.inr (.inl (by decide))) (.inr (by decide)) (.inr (by decide))).trans route.backlink,
      (full _ 7 (.inl (newPub _)) (.inr (by decide)) (.inr (by decide))).trans route.target,(keys.trans fr.keys) ▸ route.live⟩
    intro f hf
    rcases hf with rfl|rfl <;> exact full _ _ (.inr (.inl (by decide))) (.inl nonbase) (.inr (by decide))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
