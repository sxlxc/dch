module

public import DCH.Merger.Machine.LostEqualityDirectory

/-! From actual selected endpoint addresses, read the indexed predecessor
and then its source-thread successor. This returns exactly the first and
stop cells of any historical slice, including an empty slice. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Historical
open scoped Classical

variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

def Keys (h : Storage) (owners cells : List ℕ) := List.Forall₂ (fun owner i => read h owner 8=some (.ptr i)) owners cells

structure Directory (h : Storage) (guard : End→ℕ) {a b : End} (ss : Sites table a b) (first : ℕ) (xs : List SiteRow) : Prop where
  names : Keys h ((a::ss.records).map guard) (first::xs.map SiteRow.addr)
  initial : read h first 1=some (rowHead xs)
  links : Stream h xs

theorem Stamped.keys_on {h k xs} (written : Stamped h k xs) : Keys k (xs.map Prod.snd) (xs.map Prod.fst) := by
  have build (rs : Stamps) (sub : ∀v∈rs,v∈xs) : Keys k (rs.map Prod.snd) (rs.map Prod.fst) := by
    induction rs with
    | nil => exact .nil
    | cons v vs ih => exact .cons (written.2.1 _ _ (sub v List.mem_cons_self)) (ih (fun a m => sub a (.tail _ m)))
  exact build xs (fun _ => id)

theorem stream_after_stamps {h k : Storage} {rs xs} (out : Stamped h k rs) (stream : Stream h xs) : Stream k xs := by
  have ends {e : EndRow} (old : e.Stored h) : e.Stored k := by
    obtain ⟨d,pos,num,den⟩ := old.column
    exact ⟨⟨d,pos,(out.2.2 _ _ (.inr (by decide))).trans num,(out.2.2 _ _ (.inr (by decide))).trans den⟩,
      fun f => (out.2.2 _ _ (.inr (by cases f <;> decide))).trans (old.shells f)⟩
  induction xs with
  | nil => trivial
  | cons z zs ih =>
    refine ⟨⟨(out.2.2 _ 1 (.inr (by decide))).trans stream.1.1,(out.2.2 _ 0 (.inr (by decide))).trans stream.1.2.1,?_⟩,ih stream.2⟩
    intro a b eq
    have got := stream.1.2.2 a b eq
    exact ⟨(out.2.2 _ 2 (.inr (by decide))).trans got.1,ends got.2.1,ends got.2.2⟩

theorem Directory.published {h k : Storage} {guard : End→ℕ} {a b : End} {ss : Sites table a b}
    {first xs rs} (out : Stamped h k rs)
    (owners : rs.map Prod.snd=(a::ss.records).map guard) (cells : rs.map Prod.fst=first::xs.map SiteRow.addr)
    (initial : read h first 1=some (rowHead xs)) (stream : Stream h xs) :
    Directory k guard ss first xs := by
  exact ⟨owners ▸ cells ▸ out.keys_on,(out.2.2 _ 1 (.inr (by decide))).trans initial,stream_after_stamps out stream⟩

theorem SiteImage.append {row : E→EndRow} {a b c : End} {s : Sites table a b} {t : Sites table b c} {xs ys}
    (one : SiteImage row s xs) (two : SiteImage row t ys) : SiteImage row (s.append t) (xs++ys) := by
  induction one with
  | nil => exact two
  | forward v no u ok width _ ih => exact .forward v no u ok width (ih two)
  | reverse v ends width neg _ ih => exact .reverse v ends width neg (ih two)

def predecessor (header : ℕ) : List SiteRow→ℕ | []=>header | v::vs=>predecessor v.addr vs

theorem after_prefix {h : Storage} {row : E→EndRow} {a b : End} {s : Sites table a b} {xs}
    (img : SiteImage row s xs) (guard : End→ℕ) (first : ℕ) (ys : List SiteRow) (tail : List End)
    (names : Keys h ((a::(s.records++tail)).map guard) (first::(xs++ys).map SiteRow.addr))
    (start : read h first 1=some (rowHead (xs++ys))) (links : Stream h (xs++ys)) :
    read h (guard b) 8=some (.ptr (predecessor first xs)) ∧ read h (predecessor first xs) 1=some (rowHead ys) := by
  induction img generalizing first with
  | nil => exact ⟨(List.forall₂_cons.mp names).1,start⟩
  | forward v _ _ _ _ _ ih => exact ih v.addr (List.forall₂_cons.mp names).2 links.1.1 links.2
  | reverse v _ _ _ _ ih => exact ih v.addr (List.forall₂_cons.mp names).2 links.1.1 links.2

def positions : Code :=
  .seq (load 60 8 68) <| .seq (load 68 1 52) <| .seq (load 61 8 69) (load 69 1 55)

theorem positions_run (s : Mem) {guard : End→ℕ} {a b p q : End} {ss : Sites table a b}
    (part : ss.Local p q) {row : E→EndRow} {first xs} (index : Directory s.heap guard ss first xs)
    {P loc room} (w : Window row part s.heap P loc room) (split_ : xs=w.before++w.middle++w.after_)
    (lp : s.reg 60=.ptr (guard p)) (rq : s.reg 61=.ptr (guard q)) :
    ∃t,(positions.code 5).Runs s t positions.cost s.size ∧ t.heap=s.heap ∧
      t.reg 52=headTo (rowHead w.after_) w.middle ∧ t.reg 55=rowHead w.after_ ∧
      t.reg 68=.ptr (predecessor first w.before) ∧ t.reg 69=.ptr (predecessor first (w.before++w.middle)) ∧
      ∀ i : Reg,i∉[52,55,68,69] → t.reg i=s.reg i := by
  have recs : ss.records=part.before.records++part.live.records++part.after.records := by simpa only [Sites.append_records,List.append_assoc] using congrArg Sites.records part.same
  have names := index.names
  rw [recs,split_] at names
  have link := index.links
  have first_ := index.initial
  rw [split_] at link first_
  let i := predecessor first w.before
  obtain ⟨li,ls⟩ := after_prefix w.first guard first (w.middle++w.after_) (part.live.records++part.after.records)
    (by simpa only [List.append_assoc] using names) (by simpa only [List.append_assoc] using first_) (by simpa only [List.append_assoc] using link)
  let j := predecessor first (w.before++w.middle)
  obtain ⟨rj,rt⟩ := after_prefix (w.first.append w.changed) guard first w.after_ part.after.records
    (by simpa only [Sites.append_records] using names) first_ link
  let u := s.put 68 (.ptr i)
  let v := u.put 52 (rowHead (w.middle++w.after_))
  let k := v.put 69 (.ptr j)
  let t := k.put 55 (rowHead w.after_)
  have one : (load 60 8 68 : Code).exec s=some u := read_exec lp li
  have two : (load 68 1 52 : Code).exec u=some v := read_exec rfl ls
  have three : (load 61 8 69 : Code).exec v=some k := read_exec (s:=v) rq rj
  have four : (load 69 1 55 : Code).exec k=some t := read_exec rfl rt
  have exec : positions.exec s=some t := by simp only [positions,Script.exec,one,Option.bind_some,two,three,four]
  refine ⟨t,(positions.sound 5 exec).1,rfl,?_,rfl,rfl,rfl,?_⟩
  · change rowHead (w.middle++w.after_)=headTo _ w.middle
    cases w.middle <;> rfl
  · intro i neq
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at neq
    simp [t,k,v,u,Store.put,neq]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
